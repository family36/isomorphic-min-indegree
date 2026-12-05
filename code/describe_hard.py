"""List the classes with the largest delta^-(f) (n = 4) in a readable structural form."""
import sys
from collections import Counter

import numpy as np

from solve_classes import class_array


def components(f):
    N = len(f)
    seen = [-1] * N
    comps = []
    for x in range(N):
        if seen[x] >= 0:
            continue
        path = []
        y = x
        while seen[y] == -1:
            seen[y] = -2
            path.append(y)
            y = f[y]
        cid = seen[y] if seen[y] >= 0 else len(comps)
        if seen[y] == -2:                     # new cycle found
            comps.append(set())
        for z in path:
            seen[z] = cid
        comps[cid].update(path)
    return comps


def describe(f):
    N = len(f)
    indeg = Counter(f)
    parts = []
    for comp in components(f):
        y = min(comp)
        for _ in range(N):
            y = f[y]
        cyc = [y]
        z = f[y]
        while z != y:
            cyc.append(z)
            z = f[z]
        oncyc = set(cyc)

        def tree(r):                          # nested tuple of the in-tree hanging at r (not via cycle)
            ch = sorted((tree(x) for x in comp if f[x] == r and x not in oncyc), key=repr)
            return tuple(ch)
        parts.append((len(comp), len(cyc), [tree(r) for r in cyc]))
    parts.sort(key=lambda p: (-p[0], p[1]))
    fib = sorted((indeg.get(y, 0) for y in range(N)), reverse=True)
    return parts, fib


def leg_form(t):
    """Compact form: a tree = list of children; a path of length k is written P_k."""
    def depth_path(t):
        k = 0
        while len(t) == 1:
            t = t[0]
            k += 1
        return k if len(t) == 0 else None
    k = depth_path(t)
    if k is not None:
        return f"P{k}"
    return "[" + ",".join(leg_form(c) for c in t) + "]"


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    N = 1 << n
    val = np.load(f"delta_classes_n{n}.npy")
    F = class_array(N)
    target = int(sys.argv[2]) if len(sys.argv) > 2 else int(val.max())
    idx = np.nonzero(val == target)[0]
    print(f"n={n}: {len(idx)} classes with delta^-(f) = {target}")
    shapes = Counter()
    for g in idx:
        f = F[g].tolist()
        parts, fib = describe(f)
        txt = " + ".join(
            (f"fix{''.join('('+leg_form(t)+')' for t in trees)}" if L == 1 else
             f"cyc{L}[{','.join(leg_form(t) for t in trees)}]")
            for (m, L, trees) in parts)
        shapes[txt] += 1
        print(f"  {txt:70s} fibres={fib[:6]}  f={f}")
