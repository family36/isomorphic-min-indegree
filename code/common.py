"""Shared helpers for the (s,t)-criterion of delta^-(f).

Criterion (proved in ../speedup_design.md, section 1). Let N = 2^n, f: [N] -> [N].
For a set C of states with |C| = N/2 put
    t(C) = #{x : f(x) in C}            (number of arcs x -> f(x) whose head is in C)
    s(C) = #{x in C : f(x) in C}       (number of arcs with both ends in C)
Then delta^-(f) <= d  iff  some C with |C| = N/2 satisfies
    (A) d >= 1 and 2^(n-d) | s and 2^(n-d) | t            (output bit i is among the d variables), or
    (B) d <= n-1 and t = 2s and 2^(n-d-1) | s              (output bit i is not among them).
"""
import ctypes
import sys

import numpy as np


def set_below_normal():
    """Lower this process to BELOW_NORMAL priority (Windows); no-op elsewhere."""
    if sys.platform == "win32":
        k32 = ctypes.windll.kernel32
        k32.SetPriorityClass(k32.GetCurrentProcess(), 0x00004000)


def ok_d(s, t, n, d):
    """True iff a balanced C with these (s, t) witnesses delta^-(f) <= d."""
    if d >= 1:
        m = 1 << (n - d)
        if s % m == 0 and t % m == 0:
            return True
    if d <= n - 1:
        h = 1 << (n - d - 1)
        if t == 2 * s and s % h == 0:
            return True
    return False


def mind_table(n):
    """mind[s, t] = least d such that a balanced C with these (s, t) witnesses delta^-(f) <= d."""
    N = 1 << n
    tab = np.full((N + 1, N + 1), n, np.int8)
    for s in range(N + 1):
        for t in range(N + 1):
            for d in range(n + 1):
                if ok_d(s, t, n, d):
                    tab[s, t] = d
                    break
    return tab


def balanced_masks(N):
    """All subsets of [N] of size N/2, as integer bitmasks (bit x = state x)."""
    from itertools import combinations
    out = []
    for comb in combinations(range(N), N // 2):
        m = 0
        for x in comb:
            m |= 1 << x
        out.append(m)
    return np.array(out, np.int64)
