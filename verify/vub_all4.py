"""n=4: every isomorphism class (from enumerate_fg.py) has a balanced C with alpha,beta even.
Also: parity check of the proof's intermediate claim (number of such C avoiding a fixed
vertex v0 is odd) on all classes, for v0 = 0 and v0 = 15; and on a few n=5 maps."""
import ctypes, os, sys, time, random
os.environ.setdefault("NUMBA_NUM_THREADS", "8")
try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass
import numpy as np
import numba as nb
from math import factorial
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "code"))


@nb.njit(cache=True)
def popc(x):
    c = 0
    while x:
        x &= x - 1
        c += 1
    return c


@nb.njit(cache=True)
def tables(f, N):
    nbytes = (N + 7) // 8
    single = np.zeros(N, np.int64)
    for v in range(N):
        single[f[v]] |= (1 << v)
    tab = np.zeros((nbytes, 256), np.int64)
    for b in range(nbytes):
        for byte in range(1, 256):
            low = byte & (-byte)
            j = 0
            while (1 << j) != low:
                j += 1
            w = 8 * b + j
            tab[b, byte] = tab[b, byte & (byte - 1)] | (single[w] if w < N else 0)
    return tab


@nb.njit(cache=True)
def scan(f, N, mod, avoid, stop_first):
    tab = tables(f, N)
    H = N // 2
    full = (1 << N) - 1
    C = (1 << H) - 1
    cnt = 0
    while C <= full:
        if avoid < 0 or not ((C >> avoid) & 1):
            T = 0
            for b in range(tab.shape[0]):
                T |= tab[b, (C >> (8 * b)) & 255]
            if popc(C & ~T) % mod == 0 and popc(T & ~C) % mod == 0:
                cnt += 1
                if stop_first:
                    return cnt
        u = C & -C
        r = C + u
        C = (((r ^ C) >> 2) // u) | r
    return cnt


@nb.njit(parallel=True, cache=True)
def all_classes(F, mod, avoid, stop_first):
    out = np.zeros(F.shape[0], np.int64)
    for i in nb.prange(F.shape[0]):
        out[i] = scan(F[i].astype(np.int64), F.shape[1], mod, avoid, stop_first)
    return out


def burnside_count(N):
    # number of conjugacy classes of maps on N points: average over S_N of #commuting maps
    def parts(n, mx):
        if n == 0:
            yield []
            return
        for p in range(min(n, mx), 0, -1):
            for r in parts(n - p, p):
                yield [p] + r
    tot = Fraction(0)
    for lam in parts(N, N):
        mcount = {}
        for p in lam:
            mcount[p] = mcount.get(p, 0) + 1
        z = 1
        for i, mi in mcount.items():
            z *= i ** mi * factorial(mi)
        fix = 1
        for i, mi in mcount.items():
            fix *= sum(j * mj for j, mj in mcount.items() if i % j == 0) ** mi
        tot += Fraction(fix, z)
    return tot


if __name__ == "__main__":
    nb.set_num_threads(8)
    from enumerate_fg import graph_maps_array
    t0 = time.time()
    F, _ = graph_maps_array(16)
    print("classes:", F.shape, "burnside (own):", burnside_count(16), f"{time.time()-t0:.1f}s")
    ex = all_classes(F, 2, -1, True)
    print("classes with no (A) d=3 cut:", int((ex == 0).sum()), f"{time.time()-t0:.1f}s")
    # sanity of the class arrays: each row is a map on 16 points
    assert F.min() >= 0 and F.max() <= 15
    for v0 in (0, 15):
        par = all_classes(F, 2, v0, False)
        print(f"v0={v0}: classes with even count of (A) cuts avoiding v0:", int((par % 2 == 0).sum()),
              " min count:", int(par.min()), f"{time.time()-t0:.1f}s")
    # n=5 parity on a few maps
    random.seed(7)
    sys.path.insert(0, os.path.dirname(__file__))
    from vub import adversarial
    maps = [f for _, f in adversarial(5)] + [[random.randrange(32) for _ in range(32)] for _ in range(3)]
    for f in maps[:12]:
        c = scan(np.array(f, np.int64), 32, 4, 31, False)
        print("n=5 count avoiding v0=31:", c, "odd" if c % 2 else "EVEN!", f"{time.time()-t0:.1f}s")
