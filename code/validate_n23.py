"""Validate the (s,t)-criterion against the brute-force data for n = 2, 3.

For every labelled f in F(n,2) (N^N maps, N = 2^n) compute delta^-(f) as
    min over balanced C of mind[s(C), t(C)]
and compare the histogram with the exhaustive relabeling search of ../delta3_exact.py:
    n = 2: 0: 88, 1: 168
    n = 3: 0: 2015454, 1: 14501250, 2: 260512, 3: 0
Usage: NUMBA_NUM_THREADS=8 python validate_n23.py
"""
import os
import time

os.environ.setdefault("NUMBA_NUM_THREADS", "8")
import numba as nb
import numpy as np

from common import balanced_masks, mind_table, set_below_normal

EXPECTED = {2: [88, 168, 0], 3: [2015454, 14501250, 260512, 0]}


@nb.njit(cache=True)
def delta_of(f, N, masks, mind):
    best = 99
    for ci in range(masks.shape[0]):
        C = masks[ci]
        s = 0
        t = 0
        for x in range(N):
            if (C >> f[x]) & 1:
                t += 1
                if (C >> x) & 1:
                    s += 1
        v = mind[s, t]
        if v < best:
            best = v
            if best == 0:
                break
    return best


@nb.njit(parallel=True, cache=True)
def histogram_all(n, masks, mind):
    N = 1 << n
    total = N ** N
    nt = nb.get_num_threads()
    hist = np.zeros((nt, n + 1), np.int64)
    chunk = total // nt + 1
    for th in nb.prange(nt):
        f = np.zeros(N, np.int64)
        lo = th * chunk
        hi = min(total, lo + chunk)
        for code in range(lo, hi):
            c = code
            for x in range(N):
                f[x] = c % N
                c //= N
            hist[th, delta_of(f, N, masks, mind)] += 1
    return hist.sum(0)


if __name__ == "__main__":
    set_below_normal()
    for n in (2, 3):
        N = 1 << n
        t0 = time.time()
        h = histogram_all(n, balanced_masks(N), mind_table(n))
        print(f"n={n}: histogram of delta^-(f) over all {N**N} maps: {h.tolist()}"
              f"  expected {EXPECTED[n][:n+1]}  match={h.tolist() == EXPECTED[n][:n+1]}  ({time.time()-t0:.1f}s)")
