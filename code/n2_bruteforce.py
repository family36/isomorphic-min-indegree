"""delta^-(2,2) from the definition: all 4^4 maps f on {0,1}^2, all 4! relabelings pi.

For h = pi f pi^{-1}, coordinate i depends on input j if flipping bit j of some x changes bit i of h(x)
(loops counted). delta^-(f) = min over pi of the minimum in-degree of G(h); delta^-(2,2) = max over f.
States are integers 0..3 with bit i = coordinate i.
Usage: python n2_bruteforce.py
"""
import itertools
from collections import Counter

N, n = 4, 2


def min_indegree(h):
    best = n
    for i in range(n):
        deg = sum(
            any(((h[x] >> i) & 1) != ((h[x ^ (1 << j)] >> i) & 1) for x in range(N))
            for j in range(n)
        )
        best = min(best, deg)
    return best


def delta(f):
    best = n
    for pi in itertools.permutations(range(N)):
        inv = [0] * N
        for a, b in enumerate(pi):
            inv[b] = a
        h = [pi[f[inv[x]]] for x in range(N)]
        best = min(best, min_indegree(h))
        if best == 0:
            break
    return best


if __name__ == "__main__":
    hist = Counter(delta(f) for f in itertools.product(range(N), repeat=N))
    print("distribution of delta^-(f) over all 256 maps:", dict(sorted(hist.items())))
    print("delta^-(2,2) =", max(hist))
    print("example f = (0,0,1,2): delta^- =", delta((0, 0, 1, 2)))
