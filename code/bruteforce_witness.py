"""Criterion-free check of delta^-(f) >= 3 for witnesses of the form
      f = K + (isolated fixed points),   K connected, containing a fixed point c,
straight from the definition: enumerate every injective placement pos: K -> {0,1}^4 with pos(c) = 0
(enough: conjugating by a translation x -> x xor v only flips coordinates, which preserves the
dependency digraph), put the isolated fixed points on the remaining vertices (their order does not
matter: h is the identity there), form h = pos f pos^-1 and compute the least in-degree of G(h).
Every conjugate of f is reached up to translation, so  min over placements = delta^-(f).
Usage: NUMBA_NUM_THREADS=8 python bruteforce_witness.py
"""
import os
import time

os.environ.setdefault("NUMBA_NUM_THREADS", "8")
import numba as nb
import numpy as np

from common import set_below_normal

n, N = 4, 16


@nb.njit(cache=True)
def min_indeg(h):
    best = n
    for i in range(n):
        c = 0
        for j in range(n):
            b = 1 << j
            for x in range(N):
                if (x & b) == 0 and ((h[x] ^ h[x | b]) >> i) & 1:
                    c += 1
                    break
        if c < best:
            best = c
    return best


@nb.njit(cache=True)
def search(fK, k, first, second, hist):
    """DFS over placements of K's nodes 1..k-1 (node 0 = the fixed point c at position 0);
    nodes 1 and 2 are pinned to positions first, second (parallel split)."""
    pos = np.zeros(k, np.int64)
    used = np.zeros(N, np.int64)
    used[0] = 1
    pos[1] = first
    used[first] = 1
    pos[2] = second
    used[second] = 1
    h = np.arange(N)
    nxt = np.zeros(k, np.int64)        # next candidate position for each depth
    depth = 3
    nxt[3] = 0
    while depth >= 3:
        if depth == k:
            for x in range(N):
                h[x] = x
            for v in range(k):
                h[pos[v]] = pos[fK[v]]
            hist[min_indeg(h)] += 1
            depth -= 1
            used[pos[depth]] = 0
            continue
        p = nxt[depth]
        while p < N and used[p]:
            p += 1
        if p == N:
            depth -= 1
            if depth >= 3:
                used[pos[depth]] = 0
            continue
        pos[depth] = p
        used[p] = 1
        nxt[depth] = p + 1
        depth += 1
        if depth < k:
            nxt[depth] = 0
    return hist


@nb.njit(parallel=True, cache=True)
def run(fK, k):
    tasks = (N - 1) * (N - 2)
    H = np.zeros((tasks, n + 1), np.int64)
    for t in nb.prange(tasks):
        a = 1 + t // (N - 2)
        b0 = t % (N - 2)
        b = 1 + b0 if 1 + b0 < a else 2 + b0
        search(fK, k, a, b, H[t])
    return H.sum(0)


WITNESSES = {
    # local maps of K (node 0 is put at vertex 0). The rest of the 16 points are fixed points.
    "spider legs (7,1) + 7 fixed points": [0, 0, 1, 2, 3, 4, 5, 6, 0],
    "spider legs (3,3,2) + 7 fixed points": [0, 0, 1, 2, 0, 4, 5, 0, 7],
    "7-cycle with two leaves on one cycle point + 7 fixed points": [1, 2, 3, 4, 5, 6, 0, 6, 6],
    "control: spider legs (4,4) + 7 fixed points (criterion: 1)": [0, 0, 1, 2, 3, 0, 5, 6, 7],
    "spider legs (3,3,3) + 6 fixed points": [0, 0, 1, 2, 0, 4, 5, 0, 7, 8],
}

if __name__ == "__main__":
    set_below_normal()
    for name, fK in WITNESSES.items():
        fK = np.array(fK, np.int64)
        t0 = time.time()
        hist = run(fK, len(fK))
        f16 = fK.tolist() + list(range(len(fK), N))
        print(f"{name}: f = {f16}")
        print(f"   placements checked: {hist.sum()}  (expected 15!/{N-len(fK)}! = "
              f"{int(np.prod(np.arange(N - len(fK) + 1, N, dtype=np.float64)))})")
        print(f"   histogram of min in-degree of G(h) over placements: {hist.tolist()}"
              f"   -> delta^-(f) = {int(np.nonzero(hist)[0][0])}   ({time.time()-t0:.0f}s)")
