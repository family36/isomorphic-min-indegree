"""Independent check of the claim: every f:{0,1}^n->{0,1}^n has a balanced C with
alpha = beta = 0 mod 2^(n-3), and the resulting relabeling h has a coordinate with
in-degree (loops counted) <= 3.  Written from problem.md definitions only."""
import ctypes, os, sys, random, time
os.environ.setdefault("NUMBA_NUM_THREADS", "8")
try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass
import numpy as np
import numba as nb
nb.set_num_threads(min(8, nb.config.NUMBA_NUM_THREADS))


@nb.njit(cache=True)
def popc(x):
    c = 0
    while x:
        x &= x - 1
        c += 1
    return c


@nb.njit(cache=True)
def pre_tables(f, N):
    # tab[b, byte] = bitmask of v with f(v) in the positions 8b.. selected by byte
    nb_ = (N + 7) // 8
    tab = np.zeros((nb_, 256), np.int64)
    for b in range(nb_):
        for byte in range(256):
            m = 0
            for v in range(N):
                w = f[v]
                if w // 8 == b and (byte >> (w % 8)) & 1:
                    m |= (1 << v)
            tab[b, byte] = m
    return tab


@nb.njit(cache=True)
def preimage(tab, C):
    T = 0
    for b in range(tab.shape[0]):
        T |= tab[b, (C >> (8 * b)) & 255]
    return T


@nb.njit(cache=True)
def find_cut(f, N, mod, start, avoid):
    """Gosper enumeration of N/2-subsets; return first C with alpha,beta = 0 mod `mod`.
    If avoid>=0, count (parity check) instead over C not containing avoid; returns -count."""
    tab = pre_tables(f, N)
    H = N // 2
    full = (1 << N) - 1
    C = (1 << H) - 1
    cnt = 0
    while C <= full:
        if avoid < 0 or not ((C >> avoid) & 1):
            T = preimage(tab, C)
            a = popc(C & ~T)
            b = popc(T & ~C)
            if a % mod == 0 and b % mod == 0:
                if avoid < 0:
                    return C
                cnt += 1
        # Gosper
        u = C & -C
        r = C + u
        C = (((r ^ C) >> 2) // u) | r
    if avoid >= 0:
        return -cnt
    return -1


def alpha_beta(f, C, N):
    a = sum(1 for v in range(N) if (C >> v) & 1 and not (C >> f[v]) & 1)
    b = sum(1 for v in range(N) if not (C >> v) & 1 and (C >> f[v]) & 1)
    return a, b


def random_cut(f, N, mod, tries):
    pts = list(range(N))
    for _ in range(tries):
        S = random.sample(pts, N // 2)
        C = 0
        for v in S:
            C |= 1 << v
        a, b = alpha_beta(f, C, N)
        if a % mod == 0 and b % mod == 0:
            return C
    return -1


def build_pi(f, C, n):
    """Relabeling from the (A) criterion with d=3, i = top coordinate n-1, J = {n-1,n-2,n-3}."""
    N = 1 << n
    T = [(C >> f[v]) & 1 for v in range(N)]  # v in f^{-1}(C)
    inC = [(C >> v) & 1 for v in range(N)]
    pi = [None] * N
    for side in (1, 0):
        pts = [v for v in range(N) if inC[v] == side and T[v] == 1] + \
              [v for v in range(N) if inC[v] == side and T[v] == 0]
        assert len(pts) == N // 2
        for idx, v in enumerate(pts):
            pi[v] = (side << (n - 1)) | idx   # idx: high 2 bits = block, low n-3 bits = position
    assert sorted(pi) == list(range(N))
    return pi


def indegrees(h, n):
    N = 1 << n
    deg = []
    for i in range(n):
        d = 0
        for j in range(n):
            if any(((h[x] >> i) & 1) != ((h[x ^ (1 << j)] >> i) & 1) for x in range(N)):
                d += 1
        deg.append(d)
    return deg


def check_map(f, n, label="", exhaustive_ok=True):
    N = 1 << n
    m = 1 << (n - 3)
    farr = np.array(f, np.int64)
    C = -1
    if n == 5:
        C = random_cut(f, N, m, 40000)
    if C < 0 and exhaustive_ok:
        C = int(find_cut(farr, N, m, 0, -1))
    assert C >= 0, ("NO CUT", label, f)
    assert bin(C).count("1") == N // 2
    a, b = alpha_beta(f, C, N)
    assert a % m == 0 and b % m == 0
    pi = build_pi(f, C, n)
    inv = [0] * N
    for v in range(N):
        inv[pi[v]] = v
    h = [pi[f[inv[y]]] for y in range(N)]
    assert all(pi[f[v]] == h[pi[v]] for v in range(N))  # pi o f = h o pi
    deg = indegrees(h, n)
    assert deg[n - 1] <= 3, (label, deg)
    return min(deg), (a, b)


# ------------------------------------------------------------------ adversarial maps
def spider(N, legs, cycle=1, iso=None):
    """cycle of length `cycle` (1 = fixed point), legs (paths) attached at cycle vertex 0,
    remaining points isolated fixed points."""
    f = list(range(N))
    for i in range(cycle):
        f[i] = (i + 1) % cycle
    nxt = cycle
    for L in legs:
        prev = 0
        for _ in range(L):
            f[nxt] = prev
            prev = nxt
            nxt += 1
    assert nxt <= N
    return f


def adversarial(n):
    N = 1 << n
    H = N // 2
    out = []
    out.append(("constant", [0] * N))
    out.append(("identity", list(range(N))))
    out.append(("N-cycle", [(v + 1) % N for v in range(N)]))
    out.append(("(N-1)-cycle+fix", [(v + 1) % (N - 1) for v in range(N - 1)] + [N - 1]))
    out.append(("H-cycle x2", [(v + 1) % H for v in range(H)] + [H + (v + 1) % H for v in range(H)]))
    if n >= 4:
        out.append(("spider(H-1,1)+iso", spider(N, [H - 1, 1])))
        out.append(("spider(H-3,3)+iso", spider(N, [H - 3, 3])))
        out.append(("spider(3,3,3)+iso", spider(N, [3, 3, 3])))
        out.append(("spider(H/2-1,H/2-1,2)+iso", spider(N, [H // 2 - 1, H // 2 - 1, 2])))
        out.append(("spider(H-2,1,1)+iso", spider(N, [H - 2, 1, 1])))
    if n == 5:
        out.append(("spider(7,3,2,2,2)+15iso", spider(N, [7, 3, 2, 2, 2])))
        out.append(("7cyc legs(3,3,3,2)+14iso", spider(N, [3, 3, 3, 2], cycle=7)))
        out.append(("7cyc legs(3,3,2,2)+iso", spider(N, [3, 3, 2, 2], cycle=7)))
        out.append(("7cyc 10 leaves+15iso", spider(N, [1] * 10, cycle=7)))
        out.append(("spider(8,1^10)+13iso", spider(N, [8] + [1] * 10)))
        out.append(("spider(1,3,5)+iso", spider(N, [1, 3, 5])))
        out.append(("spider(1,1,7)+iso", spider(N, [1, 1, 7])))
        out.append(("spider(15,1)+(15 iso)", spider(N, [15, 1])))
    if n == 3:
        out.append(("spider(3,1)", spider(N, [3, 1])))
    return out


def hard_n4():
    res = []
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "hard_classes_n4.txt")
    for line in open(p, encoding="utf-8"):
        if "f=[" in line:
            s = line.split("f=[")[1].split("]")[0]
            res.append([int(t) for t in s.split(",")])
    return res


def lift_n5(f16):
    """pad a 16-point map with 16 isolated fixed points, and also subdivide a nonloop arc."""
    return list(f16) + list(range(16, 32))


if __name__ == "__main__":
    random.seed(12345)
    t0 = time.time()
    for n in (3, 4, 5):
        N = 1 << n
        cnt = 0
        mins = {}
        for lab, f in adversarial(n):
            md, ab = check_map(f, n, lab)
            print(f"n={n} {lab:28s} (alpha,beta)={ab} min indeg of h={md}")
            cnt += 1
        # random maps / permutations
        R = {3: 3000, 4: 3000, 5: 400}[n]
        for _ in range(R):
            f = [random.randrange(N) for _ in range(N)]
            check_map(f, n, "rand"); cnt += 1
            p = list(range(N)); random.shuffle(p)
            check_map(p, n, "perm"); cnt += 1
            # random small core + isolated fixed points
            k = random.randint(H := N // 2, N) if n >= 4 else N
            core = [random.randrange(k) for _ in range(k)]
            check_map(core + list(range(k, N)), n, "core+iso"); cnt += 1
        print(f"n={n}: {cnt} maps OK ({time.time()-t0:.1f}s)")
    hn = hard_n4()
    print("hard n=4 classes:", len(hn))
    for f in hn:
        md, ab = check_map(f, 4, "hard4")
        md5, ab5 = check_map(lift_n5(f), 5, "hard4 padded to n=5")
        # subdivide every nonloop arc of the 16-point map -> up to 32 points
        g = list(f)
        for v in range(16):
            if f[v] != v and len(g) < 32:
                w = len(g); g.append(f[v]); g[v] = w
        g += list(range(len(g), 32))
        check_map(g, 5, "hard4 subdivided")
    print("hard n=4 classes and lifts OK", f"({time.time()-t0:.1f}s)")
