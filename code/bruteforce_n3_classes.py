"""Exact delta^-(f) for the 951 classes at n = 3 straight from the definition (all 8! relabelings,
no criterion, no early exit except at 0), compared with the (s,t)-criterion class by class."""
import itertools
import os
import time

os.environ.setdefault("NUMBA_NUM_THREADS", "8")
import numba as nb
import numpy as np

from common import set_below_normal
from solve_classes import class_array, run_all
from common import balanced_masks, mind_table

n, N = 3, 8


@nb.njit(cache=True)
def md(h):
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
def exact_all(F, perms):
    G = F.shape[0]
    out = np.zeros(G, np.int8)
    for g in nb.prange(G):
        h = np.zeros(N, np.int64)
        best = n
        for p in range(perms.shape[0]):
            for x in range(N):
                h[perms[p, x]] = perms[p, F[g, x]]
            v = md(h)
            if v < best:
                best = v
                if best == 0:
                    break
        out[g] = best
    return out


if __name__ == "__main__":
    set_below_normal()
    F = class_array(N)
    perms = np.array(list(itertools.permutations(range(N))), np.int64)
    t0 = time.time()
    ex = exact_all(F, perms)
    crit, _ = run_all(F, n, balanced_masks(N), mind_table(n))
    print("exact (all 8! relabelings):", np.bincount(ex, minlength=4).tolist(),
          " criterion:", np.bincount(crit, minlength=4).tolist(),
          " classes that disagree:", int(np.sum(ex != crit)), f" ({time.time()-t0:.1f}s)")
