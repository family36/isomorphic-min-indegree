"""Exact delta^-(f) for ONE map f on N = 2^n <= 64 points in polynomial time (no search over C).

Cut form of the criterion: for C with |C| = N/2 let
    alpha(C) = #{x in C : f(x) not in C}   (arcs leaving C),  beta(C) = #{x not in C : f(x) in C}  (arcs entering C).
delta^-(f) <= d  iff some balanced C has
    (A) d >= 1, alpha = beta = 0 (mod 2^(n-d))     or     (B) d <= n-1, alpha + beta = N/2, beta = 0 (mod 2^(n-d-1)).
A tree/cycle DP computes the set of achievable (k = |C|, alpha, beta) for all C (k, alpha, beta capped at N/2);
sets are 2-D arrays over (k, alpha) of 64-bit masks over beta.
"""
import sys

import numba as nb
import numpy as np


@nb.njit(cache=True)
def conv(A, B, K):
    R = np.zeros_like(A)
    full = (np.uint64(1) << np.uint64(K + 1)) - np.uint64(1) if K + 1 < 64 else ~np.uint64(0)
    for k1 in range(K + 1):
        for a1 in range(K + 1):
            w1 = A[k1, a1]
            if w1 == 0:
                continue
            for k2 in range(K + 1 - k1):
                for a2 in range(K + 1 - a1):
                    w2 = B[k2, a2]
                    if w2 == 0:
                        continue
                    acc = np.uint64(0)
                    w = w1
                    b = 0
                    while w != 0:
                        if w & np.uint64(1):
                            acc |= w2 << np.uint64(b)
                        w >>= np.uint64(1)
                        b += 1
                    R[k1 + k2, a1 + a2] |= acc & full
    return R


@nb.njit(cache=True)
def shift(A, dk, da, db, K):
    R = np.zeros_like(A)
    full = (np.uint64(1) << np.uint64(K + 1)) - np.uint64(1) if K + 1 < 64 else ~np.uint64(0)
    for k in range(K + 1 - dk):
        for a in range(K + 1 - da):
            R[k + dk, a + da] = (A[k, a] << np.uint64(db)) & full
    return R


def unit(K, k=0):
    A = np.zeros((K + 1, K + 1), np.uint64)
    A[k, 0] = 1
    return A


def arc(A, bu, bv, K):
    """Add the arc u -> v given memberships bu (tail) and bv (head)."""
    if bu == 1 and bv == 0:
        return shift(A, 0, 1, 0, K)
    if bu == 0 and bv == 1:
        return shift(A, 0, 0, 1, K)
    return A


def achievable(f):
    N = len(f)
    K = N // 2
    oncyc = [False] * N
    col = [0] * N
    for s in range(N):
        path, x = [], s
        while col[x] == 0:
            col[x] = 1
            path.append(x)
            x = f[x]
        if col[x] == 1:
            y = x
            while True:
                oncyc[y] = True
                y = f[y]
                if y == x:
                    break
        for z in path:
            col[z] = 2
    ch = [[] for _ in range(N)]
    for x in range(N):
        if not oncyc[x]:
            ch[f[x]].append(x)

    def tree(v):                            # [S0, S1]: membership of v = 0 / 1
        S = [unit(K, 0), unit(K, 1)]
        for u in ch[v]:
            Tu = tree(u)
            for bv in (0, 1):
                contrib = arc(Tu[0], 0, bv, K) | arc(Tu[1], 1, bv, K)
                S[bv] = conv(S[bv], contrib, K)
        return S

    total = unit(K, 0)
    seen = [False] * N
    for r0 in range(N):
        if not oncyc[r0] or seen[r0]:
            continue
        cyc = []
        y = r0
        while not seen[y]:
            seen[y] = True
            cyc.append(y)
            y = f[y]
        T = [tree(r) for r in cyc]
        if len(cyc) == 1:
            comp = T[0][0] | T[0][1]
        else:
            M = {(b0, bj): (T[0][b0] if b0 == bj else np.zeros_like(T[0][0])) for b0 in (0, 1) for bj in (0, 1)}
            for j in range(1, len(cyc)):
                newM = {}
                for b0 in (0, 1):
                    for bj in (0, 1):
                        acc = np.zeros_like(T[0][0])
                        for bp in (0, 1):
                            acc |= arc(M[(b0, bp)], bp, bj, K)
                        newM[(b0, bj)] = conv(acc, T[j][bj], K)
                M = newM
            comp = np.zeros_like(T[0][0])
            for b0 in (0, 1):
                for bl in (0, 1):
                    comp |= arc(M[(b0, bl)], bl, b0, K)
        total = conv(total, comp, K)
    return total


def least_d(alpha, beta, n):
    N = 1 << n
    for d in range(n + 1):
        if d >= 1:
            m = 1 << (n - d)
            if alpha % m == 0 and beta % m == 0:
                return d
        if d <= n - 1 and alpha + beta == N // 2 and beta % (1 << (n - d - 1)) == 0:
            return d
    return n


def delta(f):
    N = len(f)
    n = N.bit_length() - 1
    K = N // 2
    tot = achievable(f)
    best = n
    for a in range(K + 1):
        w = int(tot[K, a])
        b = 0
        while w:
            if w & 1:
                best = min(best, least_d(a, b, n))
            w >>= 1
            b += 1
    return best


def spider(legs, N):
    """Fixed centre 0 with in-paths of the given numbers of nodes; remaining points are fixed points."""
    f = [0]
    for L in legs:
        prev = 0
        for _ in range(L):
            f.append(prev)
            prev = len(f) - 1
    f += list(range(len(f), N))
    assert len(f) == N
    return f


if __name__ == "__main__":
    from common import set_below_normal
    set_below_normal()
    import time
    # 1) cross-check against the class computation at n = 4
    from solve_classes import class_array
    val = np.load("delta_classes_n4.npy")
    F = class_array(16)
    rng = np.random.default_rng(1)
    idx = np.concatenate([np.nonzero(val >= 2)[0], rng.choice(len(F), 3000, replace=False)])
    t0 = time.time()
    bad = sum(delta(F[g].tolist()) != val[g] for g in idx)
    print(f"n=4 cross-check DP vs class search on {len(idx)} classes (all with delta>=2 + 3000 random): "
          f"disagreements {bad}  ({time.time()-t0:.0f}s)")
    # 2) spider family: fixed centre, legs summing to N/2 with some odd legs, N/2 - 1 isolated fixed points
    for n in (4, 5, 6):
        N = 1 << n
        for legs in ([N // 2 - 1, 1], [N // 2 - 3, 3], [N // 4 - 1, N // 4 - 1, 2], [N // 2 - 2, 1, 1],
                     [N // 2], [N // 4, N // 4], [N // 2 - 4, 2, 2]):
            t0 = time.time()
            d = delta(spider(legs, N))
            odd = sum(L % 2 for L in legs)
            print(f"n={n}: spider legs {legs} (odd legs: {odd}) + {N//2-1} fixed points: delta^-(f) = {d}"
                  f"  ({time.time()-t0:.2f}s)")
