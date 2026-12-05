"""Check the degree claim directly: P(x) = [4m | k][m | t][m | s] as a Boolean function on
N = 8m variables has ANF degree <= 7m-4 (n=3: N=8, n=4: N=16).  Also checks the bit lemma
numerically: bit j of an integer sum equals e_{2^j} mod 2 (via Lucas)."""
import ctypes, random
try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass
import numpy as np
from math import comb


def anf_degree(tt, N):
    a = tt.astype(np.uint8).copy()
    for i in range(N):
        a = a.reshape(-1, 2, 1 << i)
        a[:, 1, :] ^= a[:, 0, :]
        a = a.reshape(-1)
    idx = np.nonzero(a)[0]
    if len(idx) == 0:
        return -1
    pc = np.array([bin(int(i)).count("1") for i in idx])
    return int(pc.max())


def P_table(f, n):
    N = 1 << n
    m = 1 << (n - 3)
    X = np.arange(1 << N, dtype=np.int64)
    bits = [(X >> v) & 1 for v in range(N)]
    k = sum(bits)
    t = sum(bits[f[v]] for v in range(N))
    s = sum(bits[v] * bits[f[v]] for v in range(N))
    return ((k % (4 * m) == 0) & (t % m == 0) & (s % m == 0)), m


random.seed(1)
# bit lemma check
for W in range(0, 300):
    for j in range(9):
        assert comb(W, 1 << j) % 2 == (W >> j) & 1
print("bit lemma (Lucas) ok for W<300, j<9")
for n in (3, 4):
    N = 1 << n
    worst = 0
    maps = [[0] * N, list(range(N)), [(v + 1) % N for v in range(N)]]
    maps += [[random.randrange(N) for _ in range(N)] for _ in range({3: 200, 4: 12}[n])]
    if n == 4:
        maps.append([0, 0, 1, 2, 3, 4, 5, 6, 0, 9, 10, 11, 12, 13, 14, 15])
    for f in maps:
        tt, m = P_table(f, n)
        d = anf_degree(tt, N)
        worst = max(worst, d)
        assert d <= 7 * m - 4, (f, d)
        # parity: number of x with P=1 and x_{v0}=0 is even, for every v0
        X = np.arange(1 << N, dtype=np.int64)
        for v0 in range(N):
            assert int(tt[((X >> v0) & 1) == 0].sum()) % 2 == 0
    print(f"n={n}: {len(maps)} maps, max ANF degree {worst} <= 7m-4 = {7*m-4}; parity ok")
