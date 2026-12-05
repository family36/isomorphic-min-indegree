"""Independent skeptic checks (no project code used).
Q_n[s,b] = min |dep(S)| over coordinates i and subsets S of V with |S & H_i| = s, |S - H_i| = b,
where H_i = {x : x_i = 1}.  Then delta^-(f) = min over |C|=N/2 of Q_n[|C & T|, |T - C|], T = f^-1(C)
(direct bijection argument; no mod conditions used).
"""
import ctypes, sys, itertools, random
import numpy as np

if sys.platform == "win32":
    k = ctypes.windll.kernel32; k.SetPriorityClass(k.GetCurrentProcess(), 0x00004000)

def dep_of(Sset, n):
    """set of coordinates j such that 1_S depends on x_j"""
    N = 1 << n
    return [j for j in range(n) if any(((x in Sset) != ((x ^ (1 << j)) in Sset)) for x in range(N))]

def Q_full(n):
    N = 1 << n
    INF = 99
    Q = np.full((N // 2 + 1, N // 2 + 1), INF, int)
    for m in range(1 << N):
        S = {x for x in range(N) if (m >> x) & 1}
        d = len(dep_of(S, n))
        for i in range(n):
            s = sum(1 for x in S if (x >> i) & 1); b = len(S) - s
            Q[s, b] = min(Q[s, b], d)
    return Q

def Q_capped(n, cap):
    """only S depending on <= cap variables (enumerate functions on each J, |J|<=cap)"""
    N = 1 << n
    Q = np.full((N // 2 + 1, N // 2 + 1), 99, int)
    for k in range(cap + 1):
        for J in itertools.combinations(range(n), k):
            for g in range(1 << (1 << k)):
                S = set()
                for x in range(N):
                    a = 0
                    for t, j in enumerate(J):
                        a |= ((x >> j) & 1) << t
                    if (g >> a) & 1:
                        S.add(x)
                d = len(dep_of(S, n))
                for i in range(n):
                    s = sum(1 for x in S if (x >> i) & 1); b = len(S) - s
                    Q[s, b] = min(Q[s, b], d)
    return Q

def crit_ok(alpha, beta, n, d):
    """my own implementation of (A)/(B) of speedup_design.md section 1"""
    N = 1 << n
    if d >= 1 and alpha % (1 << (n - d)) == 0 and beta % (1 << (n - d)) == 0:
        return True
    if d <= n - 1 and alpha + beta == N // 2 and beta % (1 << (n - d - 1)) == 0:
        return True
    return False

def crit_min(alpha, beta, n):
    for d in range(n + 1):
        if crit_ok(alpha, beta, n, d):
            return d
    return 99

def compare_tables(n, Q, cap):
    N = 1 << n
    bad = 0
    for s in range(N // 2 + 1):
        for b in range(N // 2 + 1):
            alpha = N // 2 - s; beta = b
            c = crit_min(alpha, beta, n)
            q = Q[s, b]
            if min(c, cap + 1) != min(q, cap + 1):
                bad += 1
                print("  mismatch n", n, "s", s, "b", b, "crit", c, "def", q)
    return bad

def delta_by_C(f, n, Q):
    N = 1 << n
    best = 99
    for C in itertools.combinations(range(N), N // 2):
        Cs = set(C)
        T = {x for x in range(N) if f[x] in Cs}
        s = len(T & Cs); b = len(T) - s
        best = min(best, Q[s, b])
    return best

def delta_brute(f, n):
    """definition: min over all permutations pi of min_i |dep(h_i)|, h = pi f pi^-1"""
    N = 1 << n
    P = np.array(list(itertools.permutations(range(N))), dtype=np.int64)  # pi
    f = np.asarray(f)
    h = np.zeros_like(P)
    rows = np.arange(P.shape[0])[:, None]
    h[rows, P] = P[:, f]            # h[pi[x]] = pi[f[x]]
    best = np.full(P.shape[0], n)
    for i in range(n):
        hi = (h >> i) & 1
        cnt = np.zeros(P.shape[0], int)
        for j in range(n):
            xs = np.arange(N)
            cnt += np.any(hi[:, xs] != hi[:, xs ^ (1 << j)], axis=1)
        best = np.minimum(best, cnt)
    return int(best.min())

if __name__ == "__main__":
    # tables
    for n in (2, 3, 4):
        Q = Q_full(n)
        print(f"n={n}: definitional table vs (A)/(B): mismatches = {compare_tables(n, Q, n)}")
    Q5 = Q_capped(5, 3)
    print(f"n=5 (entries with value <= 3 only): mismatches = {compare_tables(5, Q5, 3)}")
    Q2, Q3, Q4 = Q_full(2), Q_full(3), Q_full(4)
    # (b) n=2 all maps; n=3 random
    hist = [0] * 3; mm = 0
    for f in itertools.product(range(4), repeat=4):
        a = delta_brute(f, 2); b = delta_by_C(f, 2, Q2)
        # criterion directly with alpha,beta
        c = 99
        for C in itertools.combinations(range(4), 2):
            Cs = set(C); al = sum(1 for x in Cs if f[x] not in Cs); be = sum(1 for x in range(4) if x not in Cs and f[x] in Cs)
            c = min(c, crit_min(al, be, 2))
        if not (a == b == c): mm += 1
        hist[a] += 1
    print("n=2 all 256 maps: hist", hist, "mismatches", mm)
    random.seed(12345)
    mm = 0; hist = {}
    samples = [tuple(random.randrange(8) for _ in range(8)) for _ in range(300)]
    # add structured maps likely to have delta 2: one big tail into a fixed point, perms etc.
    samples += [(0, 0, 1, 2, 3, 4, 5, 6), (1, 2, 3, 4, 5, 6, 7, 0), (0, 1, 2, 3, 4, 5, 6, 7), (1, 2, 3, 4, 5, 6, 0, 0),
                (0, 0, 1, 2, 0, 5, 6, 7), (1, 0, 3, 2, 5, 4, 7, 6), (1, 2, 0, 4, 5, 3, 7, 6)]
    for f in samples:
        a = delta_brute(f, 3); b = delta_by_C(f, 3, Q3)
        c = 99
        for C in itertools.combinations(range(8), 4):
            Cs = set(C); al = sum(1 for x in Cs if f[x] not in Cs); be = sum(1 for x in range(8) if x not in Cs and f[x] in Cs)
            c = min(c, crit_min(al, be, 3))
        if not (a == b == c):
            mm += 1; print("  mismatch", f, a, b, c)
        hist[a] = hist.get(a, 0) + 1
    print("n=3 sampled maps:", len(samples), "hist", hist, "mismatches", mm)
    # (a) n=4 witness, via definitional table over all 12870 C
    f4 = [0, 0, 1, 2, 3, 4, 5, 6, 0, 9, 10, 11, 12, 13, 14, 15]
    print("n=4 witness delta (definitional table, all C):", delta_by_C(f4, 4, Q4))
    ctrl = [0, 0, 1, 2, 3, 0, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]
    print("n=4 control spider (4,4):", delta_by_C(ctrl, 4, Q4))
    # (c) n=5 legs (15,1): K = c + legs, 15 isolated fixed points. enumerate C & K, pad with fixed points
    n = 5; N = 32
    # K points: 0 = c, path 1..15 with f(1)=0, f(k)=k-1; leg point 16 -> 0
    fK = [0] + list(range(0, 15)) + [0]
    best = 99; vals = {}
    for m in range(1 << 17):
        cK = bin(m).count("1")
        k = 16 - cK
        if k < 0 or k > 15:
            continue
        inC = [(m >> x) & 1 for x in range(17)]
        s = k + sum(1 for x in range(17) if inC[x] and inC[fK[x]])
        b = sum(1 for x in range(17) if (not inC[x]) and inC[fK[x]])
        v = Q5[s, b]
        best = min(best, v)
    print("n=5 legs (15,1): min over C of definitional value (capped at 3) =", best,
          "(99 would mean > 3)")
