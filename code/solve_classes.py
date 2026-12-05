"""delta^-(f) for every conjugacy class of maps on N = 2^n points (n = 3 or 4), via the (s,t)-criterion.

Steps
 1. enumerate one representative per class (enumerate_fg.py; count checked against A001372),
 2. for each representative compute delta^-(f) = min over balanced C of mind[s(C), t(C)]
    (early exit at the trivial lower bound: 0 if |image| <= N/2, else 1),
 3. for every class, turn the best C into an explicit relabeling pi, form h = pi f pi^-1 and check
    directly from the definition that some coordinate of h has in-degree <= the claimed value
    (this certifies every upper bound independently of the criterion's proof),
 4. for classes with delta^-(f) >= 3 (none expected) print them.
Usage: NUMBA_NUM_THREADS=8 python solve_classes.py 4
"""
import os
import sys
import time

os.environ.setdefault("NUMBA_NUM_THREADS", "8")
import numba as nb
import numpy as np

from common import balanced_masks, mind_table, set_below_normal
from enumerate_fg import all_components, gen_graph_maps

POPC = np.array([bin(i).count("1") for i in range(1 << 16)], np.uint8)
TZ = np.array([0] + [(b & -b).bit_length() - 1 for b in range(1, 256)], np.int64)


@nb.njit(cache=True)
def preimage_tables(f, N, lo, hi):
    P = np.zeros(16, np.int64)
    for x in range(N):
        P[f[x]] |= 1 << x
    lo[0] = 0
    hi[0] = 0
    for b in range(1, 256):
        y = TZ[b]
        lo[b] = lo[b & (b - 1)] | P[y]
        hi[b] = hi[b & (b - 1)] | P[y + 8]


@nb.njit(cache=True)
def best_C(f, N, masks, mind, stop, lo, hi):
    """(min over balanced C of mind[s,t], argmin C); stops early once the value is <= stop."""
    preimage_tables(f, N, lo, hi)
    best = 99
    bestC = -1
    for ci in range(masks.shape[0]):
        C = masks[ci]
        F = lo[C & 255] | hi[C >> 8]
        v = mind[POPC[F & C], POPC[F]]
        if v < best:
            best = v
            bestC = C
            if best <= stop:
                break
    return best, bestC


@nb.njit(cache=True)
def certify(f, n, C, d):
    """Build pi from C (case A if it applies, else case B), return the least in-degree of a
    coordinate of h = pi f pi^-1 (computed from the definition), or 99 if the construction fails."""
    N = 1 << n
    m = 1 << (n - d)
    s = 0
    t = 0
    for x in range(N):
        if (C >> f[x]) & 1:
            t += 1
            if (C >> x) & 1:
                s += 1
    pi = -np.ones(N, np.int64)
    caseA = d >= 1 and s % m == 0 and t % m == 0
    caseB = d <= n - 1 and t == 2 * s and s % (m // 2 if m >= 2 else 1) == 0 and m >= 2
    if caseA:
        # i = n-1 in J = top d bits; C -> labels with top bit 1. Fill cells in order, chunks of m.
        cntC = 0
        cntN = 0
        for cell in range(4):
            for x in range(N):
                inC = (C >> x) & 1
                inT = (C >> f[x]) & 1
                if inC * 2 + inT != 3 - cell:
                    continue
                if inC:
                    lab = (1 << (d - 1)) + cntC // m
                    r = cntC % m
                    cntC += 1
                else:
                    lab = cntN // m
                    r = cntN % m
                    cntN += 1
                pi[x] = (lab << (n - d)) | r
    elif caseB:
        # i = 0 not in J = top d bits; each block gets m/2 points of C (bit0 = 1) and m/2 of C^c.
        half = m // 2
        blk = 0
        for side in range(2):          # side 0: T, side 1: T^c
            cC = 0
            cN = 0
            for x in range(N):
                inT = (C >> f[x]) & 1
                if inT != 1 - side:
                    continue
                if (C >> x) & 1:
                    lab = blk + cC // half
                    pi[x] = (lab << (n - d)) | ((cC % half) << 1) | 1
                    cC += 1
                else:
                    lab = blk + cN // half
                    pi[x] = (lab << (n - d)) | ((cN % half) << 1)
                    cN += 1
            blk += cC // half
    else:
        return 99
    # pi must be a permutation
    seen = np.zeros(N, np.int64)
    for x in range(N):
        if pi[x] < 0 or pi[x] >= N or seen[pi[x]]:
            return 99
        seen[pi[x]] = 1
    h = np.zeros(N, np.int64)
    for x in range(N):
        h[pi[x]] = pi[f[x]]
    best = n
    for i in range(n):
        c = 0
        for j in range(n):
            for x in range(N):
                if ((h[x] >> i) & 1) != ((h[x ^ (1 << j)] >> i) & 1):
                    c += 1
                    break
        if c < best:
            best = c
    return best


@nb.njit(parallel=True, cache=True)
def run_all(F, n, masks, mind):
    G = F.shape[0]
    N = 1 << n
    val = np.zeros(G, np.int8)
    cert = np.zeros(G, np.int8)
    nt = nb.get_num_threads()
    chunk = G // nt + 1
    for th in nb.prange(nt):
        lo = np.zeros(256, np.int64)
        hi = np.zeros(256, np.int64)
        f = np.zeros(N, np.int64)
        for g in range(th * chunk, min(G, (th + 1) * chunk)):
            img = 0
            for x in range(N):
                f[x] = F[g, x]
                img |= 1 << f[x]
            stop = 0 if POPC[img] <= N // 2 else 1
            v, C = best_C(f, N, masks, mind, stop, lo, hi)
            val[g] = v
            cert[g] = certify(f, n, C, v)
    return val, cert


def class_array(N):
    comp_size, comp_map = all_components(N)
    buf = bytearray()
    for f in gen_graph_maps(N, comp_size, comp_map):
        buf += bytes(f)
    return np.frombuffer(bytes(buf), np.uint8).reshape(-1, N)


if __name__ == "__main__":
    set_below_normal()
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    N = 1 << n
    t0 = time.time()
    F = class_array(N)
    t1 = time.time()
    print(f"n={n}: {F.shape[0]} classes enumerated in {t1-t0:.1f}s")
    val, cert = run_all(F, n, balanced_masks(N), mind_table(n))
    t2 = time.time()
    hist = np.bincount(val, minlength=n + 1)
    print(f"class histogram of delta^-(f) (criterion): {hist.tolist()}   ({t2-t1:.1f}s incl. JIT)")
    bad = np.nonzero(cert > val)[0]
    print(f"certificates: explicit relabeling reaches the claimed value for {np.sum(cert <= val)} / {len(val)} classes;"
          f" failures: {len(bad)}; cert < claim (criterion not tight?): {int(np.sum(cert < val))}")
    top = np.nonzero(val == val.max())[0]
    print(f"max delta^-(f) = {val.max()} attained by {len(top)} classes; first examples:")
    for g in top[:5]:
        print("   f =", F[g].tolist())
    np.save(f"delta_classes_n{n}.npy", val)
