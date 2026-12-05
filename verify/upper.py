"""Independent re-check of delta^-(4,2) <= 3 over all classes.
Candidate representatives come from the project's generator (used only as a list of maps);
coverage is checked here independently: own Burnside count + own canonical form (pairwise non-iso).
Per class: definitional table Q4 (no mod conditions), explicit pi, h = pi f pi^-1, in-degrees from the definition.
"""
import os, sys, ctypes, time, hashlib, itertools
os.environ["NUMBA_NUM_THREADS"] = "8"
if sys.platform == "win32":
    k = ctypes.windll.kernel32; k.SetPriorityClass(k.GetCurrentProcess(), 0x00004000)
import numpy as np
import numba as nb
from fractions import Fraction
from math import factorial
from collections import Counter
from multiprocessing import Pool

n = 4; N = 16

def burnside(N):
    def parts(m, mx):
        if m == 0:
            yield []; return
        for p in range(min(m, mx), 0, -1):
            for r in parts(m - p, p):
                yield [p] + r
    tot = Fraction(0)
    for lam in parts(N, N):
        z = 1
        for l, c in Counter(lam).items():
            z *= l ** c * factorial(c)
        # f commuting with sigma: choose image of one point per cycle of length l,
        # must land in a cycle whose length divides l
        fx = 1
        for l in lam:
            fx *= sum(m for m in lam if l % m == 0)
        tot += Fraction(fx, z)
    assert tot.denominator == 1
    return int(tot)

def canon(f):
    N = len(f)
    indeg = [0] * N
    for y in f: indeg[y] += 1
    alive = [True] * N
    stack = [x for x in range(N) if indeg[x] == 0]
    while stack:
        x = stack.pop(); alive[x] = False
        y = f[x]; indeg[y] -= 1
        if indeg[y] == 0: stack.append(y)
    pre = [[] for _ in range(N)]
    for x in range(N):
        pre[f[x]].append(x)
    memo = {}
    def code(v):
        if v not in memo:
            memo[v] = tuple(sorted(code(u) for u in pre[v] if not alive[u]))
        return memo[v]
    seen = [False] * N; comps = []
    for x in range(N):
        if alive[x] and not seen[x]:
            cyc = []; y = x
            while not seen[y]:
                seen[y] = True; cyc.append(code(y)); y = f[y]
            comps.append(min(tuple(cyc[r:] + cyc[:r]) for r in range(len(cyc))))
    return tuple(sorted(comps))

def digests(rows):
    if sys.platform == "win32":
        k = ctypes.windll.kernel32; k.SetPriorityClass(k.GetCurrentProcess(), 0x00004000)
    return [hashlib.blake2b(repr(canon(r)).encode(), digest_size=16).digest() for r in rows.tolist()]

def build_Q():
    Q = np.full((9, 9), 99, np.int64); QS = np.zeros((9, 9), np.int64); QI = np.zeros((9, 9), np.int64)
    for m in range(1 << N):
        d = 0
        for j in range(n):
            if any(((m >> x) & 1) != ((m >> (x ^ (1 << j))) & 1) for x in range(N)):
                d += 1
        for i in range(n):
            s = sum(1 for x in range(N) if (m >> x) & 1 and (x >> i) & 1)
            b = bin(m).count("1") - s
            if s <= 8 and b <= 8 and d < Q[s, b]:
                Q[s, b] = d; QS[s, b] = m; QI[s, b] = i
    return Q, QS, QI

@nb.njit(cache=False)
def indeg_min(h):
    best = n
    for i in range(n):
        c = 0
        for j in range(n):
            for x in range(N):
                if ((h[x] >> i) & 1) != ((h[x ^ (1 << j)] >> i) & 1):
                    c += 1
                    break
        best = min(best, c)
    return best

@nb.njit(parallel=True, cache=False)
def run(F, masks, Q, QS, QI):
    G = F.shape[0]
    val = np.zeros(G, np.int64); cert = np.zeros(G, np.int64)
    for g in nb.prange(G):
        f = F[g]
        img = 0
        for x in range(N):
            img |= 1 << f[x]
        pc = 0
        for x in range(N):
            pc += (img >> x) & 1
        lb = 0 if pc <= 8 else 1
        best = 99; bC = -1
        for ci in range(masks.shape[0]):
            C = masks[ci]
            s = 0; b = 0
            for x in range(N):
                if (C >> f[x]) & 1:
                    if (C >> x) & 1:
                        s += 1
                    else:
                        b += 1
            v = Q[s, b]
            if v < best:
                best = v; bC = C
                if best <= lb:
                    break
        val[g] = best
        # explicit pi from C and the stored S, i
        C = bC
        s = 0; b = 0
        for x in range(N):
            if (C >> f[x]) & 1:
                if (C >> x) & 1:
                    s += 1
                else:
                    b += 1
        S = QS[s, b]; i = QI[s, b]
        # source classes: 0 C&T, 1 C-T, 2 T-C, 3 rest ; target classes: 0 S&H, 1 H-S, 2 S-H, 3 rest
        pi = np.full(N, -1, np.int64)
        ptr = np.zeros(4, np.int64)
        tgt = np.full((4, N), -1, np.int64); tn = np.zeros(4, np.int64)
        for y in range(N):
            inS = (S >> y) & 1; inH = (y >> i) & 1
            k = 0 if (inS and inH) else (1 if inH else (2 if inS else 3))
            tgt[k, tn[k]] = y; tn[k] += 1
        okk = True
        for x in range(N):
            inC = (C >> x) & 1; inT = (C >> f[x]) & 1
            k = 0 if (inC and inT) else (1 if inC else (2 if inT else 3))
            if ptr[k] >= tn[k]:
                okk = False
                break
            pi[x] = tgt[k, ptr[k]]; ptr[k] += 1
        if not okk:
            cert[g] = 99
            continue
        h = np.zeros(N, np.int64)
        for x in range(N):
            h[pi[x]] = pi[f[x]]
        # check pi is a permutation
        seen = 0
        for x in range(N):
            seen |= 1 << pi[x]
        if seen != (1 << N) - 1:
            cert[g] = 99
            continue
        cert[g] = indeg_min(h)
    return val, cert

if __name__ == "__main__":
    t0 = time.time()
    B = burnside(N)
    print("Burnside count of classes on 16 points:", B, " small N:", [burnside(m) for m in range(1, 10)])
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "code"))
    from solve_classes import class_array
    F = np.ascontiguousarray(class_array(N).astype(np.int64))
    print("generated maps:", F.shape, "values in range:", bool(F.min() >= 0 and F.max() < N), f"{time.time()-t0:.0f}s")
    chunks = np.array_split(F, 24)
    with Pool(6) as p:
        ds = p.map(digests, chunks)
    allD = set()
    tot = 0
    for d in ds:
        tot += len(d); allD.update(d)
    print("distinct canonical forms:", len(allD), "of", tot, f"{time.time()-t0:.0f}s")
    Q, QS, QI = build_Q()
    masks = np.array([sum(1 << x for x in c) for c in itertools.combinations(range(N), 8)], np.int64)
    val, cert = run(F, masks, Q, QS, QI)
    print("histogram of delta (definitional table):", np.bincount(val, minlength=5).tolist())
    print("max cert:", cert.max(), " cert==val for all:", bool(np.all(cert == val)), " #cert>3:", int(np.sum(cert > 3)))
    print(f"done {time.time()-t0:.0f}s")
