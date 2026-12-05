"""Canonical enumeration of unlabeled functional digraphs (endofunctions up to conjugacy) on N points.

rooted tree   = root + multiset of child trees        (children: non-increasing tuple of tree ids)
component     = directed cycle of rooted trees         (canonical: least rotation; FKM prenecklace rule)
functional g. = multiset of components                 (non-increasing tuple of component ids)
Ids are ordered by size, so the tuples above are canonical and every class appears exactly once.
Counts are checked against two independent formulas (generating functions, and Burnside over S_N).
"""
from fractions import Fraction
from math import factorial, gcd

import numpy as np


# ---------------------------------------------------------------- rooted trees
def gen_trees(M):
    size, children = [1], [()]
    first = {1: 0}                      # first id of each size
    last = {0: -1, 1: 0}                # last id with size <= m (ids sorted by size)

    def forests(S, bound):              # non-increasing id tuples, total size S, ids <= bound
        if S == 0:
            yield ()
            return
        for c in range(min(bound, last[S]), -1, -1):
            for rest in forests(S - size[c], c):
                yield (c,) + rest

    for m in range(2, M + 1):
        first[m] = len(size)
        for fo in forests(m - 1, len(size) - 1):
            size.append(m)
            children.append(fo)
        last[m] = len(size) - 1
    return size, children, last


def tree_parent_arrays(size, children):
    """Local parent array (preorder, root = 0, parent[0] = -1) for every tree id."""
    par = [None] * len(size)
    for tid in range(len(size)):
        p = [-1]
        for c in children[tid]:
            off = len(p)
            sub = par[c]
            p.append(0)
            p.extend(off + q for q in sub[1:])
        par[tid] = p
    return par


# ---------------------------------------------------------------- components (necklaces of trees)
def gen_components(m, size, last):
    """All necklaces (least rotation) of tree ids with total size m, via the FKM prenecklace rule."""
    out = []
    seq = []

    def rec(rem, p):
        if rem == 0:
            if len(seq) % p == 0:
                out.append(tuple(seq))
            return
        k = len(seq)
        lo = seq[k - p] if k else 0
        for c in range(lo, last[rem] + 1):
            seq.append(c)
            rec(rem - size[c], p if c == seq[k - p] and k else k + 1)
            seq.pop()

    rec(m, 1)
    return out


def component_map(cyc, tpar, size):
    """Local map (list of length m) of the component given by the cycle of tree ids."""
    offs, o = [], 0
    for c in cyc:
        offs.append(o)
        o += size[c]
    f = [0] * o
    L = len(cyc)
    for j, c in enumerate(cyc):
        off = offs[j]
        p = tpar[c]
        for v in range(1, len(p)):
            f[off + v] = off + p[v]
        f[off] = offs[(j + 1) % L]
    return f


# ---------------------------------------------------------------- whole graphs
def all_components(N):
    size, children, last = gen_trees(N)
    tpar = tree_parent_arrays(size, children)
    comp_size, comp_map = [], []
    for m in range(1, N + 1):
        for cyc in gen_components(m, size, last):
            comp_size.append(m)
            comp_map.append(component_map(cyc, tpar, size))
    return comp_size, comp_map


def gen_graph_maps(N, comp_size, comp_map):
    """Yield every unlabeled functional graph on N points as a list f (one per class)."""
    lastc = {}
    for i, m in enumerate(comp_size):
        lastc[m] = i
    lastc[0] = -1
    for m in range(1, N + 1):
        lastc.setdefault(m, lastc[m - 1])

    def rec(rem, bound, f):
        if rem == 0:
            yield f
            return
        for c in range(min(bound, lastc[rem]), -1, -1):
            off = len(f)
            yield from rec(rem - comp_size[c], c, f + [off + v for v in comp_map[c]])

    yield from rec(N, len(comp_size) - 1, [])


def graph_maps_array(N):
    comp_size, comp_map = all_components(N)
    rows = list(gen_graph_maps(N, comp_size, comp_map))
    return np.array(rows, np.uint8), comp_size


# ---------------------------------------------------------------- independent counts
def count_rooted(M):
    r = [0, 1]
    for n in range(1, M):
        s = 0
        for k in range(1, n + 1):
            s += sum(d * r[d] for d in range(1, k + 1) if k % d == 0) * r[n - k + 1]
        r.append(s // n)
    return r                             # r[m] = A000081(m)


def phi(n):
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def count_connected(M):
    """A002861 via C(x) = sum_d phi(d)/d * log(1/(1 - R(x^d)))."""
    r = count_rooted(M)
    C = [Fraction(0)] * (M + 1)
    for d in range(1, M + 1):
        Rd = [0] * (M + 1)
        for k in range(1, M // d + 1):
            Rd[k * d] = r[k]
        # log(1/(1-R)) = sum_j R^j / j
        P = [Fraction(0)] * (M + 1)
        P[0] = Fraction(1)
        for j in range(1, M // d + 1):
            Q = [Fraction(0)] * (M + 1)
            for a in range(M + 1):
                if P[a]:
                    for b in range(1, M + 1 - a):
                        if Rd[b]:
                            Q[a + b] += P[a] * Rd[b]
            P = Q
            for m in range(M + 1):
                C[m] += Fraction(phi(d), d) * P[m] / j
    return [int(c) for c in C]


def count_functional_gf(M):
    """A001372 as the Euler transform of A002861."""
    c = count_connected(M)
    b = [0] + [sum(d * c[d] for d in range(1, k + 1) if k % d == 0) for k in range(1, M + 1)]
    F = [1] + [0] * M
    for m in range(1, M + 1):          # a(m) = (1/m) sum_k b(k) a(m-k)
        F[m] = sum(b[k] * F[m - k] for k in range(1, m + 1)) // m
    return F


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield []
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield [p] + rest


def count_functional_burnside(N):
    """(1/N!) sum_sigma #{f : f sigma = sigma f}; for cycle lengths l_1..l_r the count is
    prod_i sum_{j : l_j | l_i} l_j (image of a representative of cycle i)."""
    tot = Fraction(0)
    for lam in partitions(N):
        z = 1
        from collections import Counter
        for l, k in Counter(lam).items():
            z *= l ** k * factorial(k)
        cnt = 1
        for li in lam:
            cnt *= sum(lj for lj in lam if li % lj == 0)
        tot += Fraction(cnt, z)
    return int(tot)


if __name__ == "__main__":
    import sys
    import time
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    t0 = time.time()
    size, children, last = gen_trees(N)
    r = count_rooted(N)
    print("rooted trees per size:", [sum(1 for s in size if s == m) for m in range(1, N + 1)])
    print("A000081 formula      :", r[1:N + 1])
    comp_size, comp_map = all_components(N)
    print("components per size  :", [comp_size.count(m) for m in range(1, N + 1)])
    print("A002861 formula      :", count_connected(N)[1:])
    ng = sum(1 for _ in gen_graph_maps(N, comp_size, comp_map))
    print(f"graphs on {N} points: {ng}   gf: {count_functional_gf(N)[N]}   burnside: {count_functional_burnside(N)}"
          f"   ({time.time()-t0:.1f}s)")
