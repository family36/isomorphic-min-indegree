"""Coverage check of the class enumeration: compute an independent canonical form of every generated
map (AHU codes of the in-trees, least rotation of each cycle, sorted components) and check that all
3,799,624 maps are pairwise non-isomorphic. Together with count = A001372(16) this shows that every
conjugacy class of maps on 16 points was enumerated exactly once.
Usage: python check_distinct.py 16   (8 worker processes at below-normal priority)
"""
import hashlib
import sys
import time
from multiprocessing import Pool

import numpy as np


def canon(f):
    N = len(f)
    ch = [[] for _ in range(N)]
    for x, y in enumerate(f):
        ch[y].append(x)
    # cycle nodes: colour 0 = new, 1 = on current path, 2 = done
    oncyc = [False] * N
    col = [0] * N
    for s in range(N):
        path = []
        x = s
        while col[x] == 0:
            col[x] = 1
            path.append(x)
            x = f[x]
        if col[x] == 1:                      # closed a new cycle at x
            y = x
            while True:
                oncyc[y] = True
                y = f[y]
                if y == x:
                    break
        for z in path:
            col[z] = 2
    memo = {}

    def code(v):
        if v in memo:
            return memo[v]
        c = "(" + "".join(sorted(code(u) for u in ch[v] if not oncyc[u])) + ")"
        memo[v] = c
        return c

    comps = []
    seen = [False] * N
    for x in range(N):
        if oncyc[x] and not seen[x]:
            cyc = []
            y = x
            while not seen[y]:
                seen[y] = True
                cyc.append(code(y))
                y = f[y]
            L = len(cyc)
            comps.append("[" + min("".join(cyc[r:] + cyc[:r]) if L == 1 else "|".join(cyc[r:] + cyc[:r])
                                   for r in range(L)) + "]")
    return "".join(sorted(comps))


def work(rows):
    from common import set_below_normal
    set_below_normal()
    return b"".join(hashlib.blake2b(canon(r).encode(), digest_size=16).digest() for r in rows.tolist())


if __name__ == "__main__":
    from solve_classes import class_array
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    t0 = time.time()
    F = class_array(N)
    chunks = np.array_split(F, 64)
    with Pool(8) as pool:
        digs = b"".join(pool.map(work, chunks))
    D = np.frombuffer(digs, dtype=np.dtype([("a", "<u8"), ("b", "<u8")]))
    u = np.unique(D)
    print(f"N={N}: maps generated {len(F)}, distinct canonical forms {len(u)}  ({time.time()-t0:.0f}s)")
