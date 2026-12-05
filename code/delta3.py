"""delta^-(3,2) by exhaustive search.
f: {0,1}^3 -> {0,1}^3 is a table of 8 values. For a conjugate h = pi f pi^{-1} (pi a permutation of the 8 states),
md(h) = min over coordinates i of the number of variables j such that h_i depends on x_j (loops counted).
delta^-(f) = min over pi of md(pi f pi^-1); delta^-(3,2) = max over f.
Since md <= 3 always and delta^-(3,2) >= 2 (Bridoux et al., Thm 2, n >= 3), it suffices to find, for every f,
a conjugate with md <= 2, or exhibit an f for which no conjugate has md <= 2.
Usage: NUMBA_NUM_THREADS=8 python delta3.py"""
import itertools, time
import numpy as np
import numba as nb

N = 8; n = 3

@nb.njit(cache=True)
def md(h):
    best = 3
    for i in range(n):
        c = 0
        for j in range(n):
            dep = False
            for x in range(N):
                if ((h[x] >> i) & 1) != ((h[x ^ (1 << j)] >> i) & 1):
                    dep = True; break
            if dep: c += 1
        if c < best: best = c
    return best

@nb.njit(parallel=True, cache=True)
def run(perms, invs):
    P = perms.shape[0]
    total = N ** N
    worst = np.zeros(nb.get_num_threads(), np.int64)
    witness = -np.ones(nb.get_num_threads(), np.int64)
    hist = np.zeros((nb.get_num_threads(), 4), np.int64)
    chunk = total // nb.get_num_threads() + 1
    for t in nb.prange(nb.get_num_threads()):
        f = np.zeros(N, np.int64); h = np.zeros(N, np.int64)
        lo = t * chunk; hi = min(total, lo + chunk)
        for code in range(lo, hi):
            c = code
            for x in range(N):
                f[x] = c % N; c //= N
            m = md(f)
            if m <= 2:
                v = m
                # delta^-(f) = min over conjugates; md(f) <= 2 already decides "<= 2"; compute exact min only if cheap
            else:
                v = 3
                for p in range(P):
                    # h = pi f pi^{-1}: h[pi[x]] = pi[f[x]]
                    for x in range(N):
                        h[perms[p, x]] = perms[p, f[x]]
                    if md(h) <= 2:
                        v = 2; break
            if v == 3:
                if worst[t] < 3:
                    witness[t] = code
                worst[t] = 3
            hist[t, v] += 1
    return worst, witness, hist

perms = np.array(list(itertools.permutations(range(N))), np.int64)
invs = np.argsort(perms, axis=1)
t0 = time.time()
worst, wit, hist = run(perms, invs)
print("max over f of (min over conjugates, capped at the first conjugate with md<=2):", worst.max())
print("witness codes with delta^-(f)=3:", [int(w) for w in wit if w >= 0])
print("histogram of recorded values (0..3):", hist.sum(0).tolist(), "total", hist.sum(), "time %.0fs" % (time.time() - t0))
