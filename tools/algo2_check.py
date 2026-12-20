"""Brute-force check of the linear-time passes of dm.c's algo2 against their
specifications (positional graph = vertices renumbered by a factorizing order).

Passes (as in dm.c):
  algo 9  : stack computation of R2 / L2 from first/last cutters ps / ds
  algo 3  : SupR / SupL (nearest interval start on the left reaching k)
  algo 5  : canonical generator R / L
  algo 6  : strong intervals by parenthesis matching
Specifications:
  F        = intervals [i, j] that are modules
  R2[i]    = first k >= i such that pair (k, k+1) has a cutter left of i (else n-1)
  L2[j]    = last k <= j such that pair (k-1, k) has a cutter right of j (else 0)
  R[i]     = max { j : [i, j] in F },  L[j] = min { i : [i, j] in F }
  strong   = intervals of F overlapping no interval of F
"""
import random, sys, itertools

def rand_graph(n, p):
    adj = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if random.random() < p:
                adj[i][j] = adj[j][i] = True
    return adj

def is_module(adj, S, n):
    S = set(S)
    for z in range(n):
        if z in S: continue
        if len({adj[z][x] for x in S}) > 1: return False
    return True

def strong_modules(adj, n):
    mods = [frozenset(S) for r in range(1, n + 1) for S in itertools.combinations(range(n), r)
            if is_module(adj, S, n)]
    def ov(a, b): return a & b and a - b and b - a
    return [m for m in mods if not any(ov(m, k) for k in mods)]

def factorizing_order(adj, n):
    st = strong_modules(adj, n)
    # DFS of the inclusion tree, random child order
    def build(S):
        kids = [m for m in st if m < S and not any(m < k < S for k in st)]
        random.shuffle(kids)
        if len(S) == 1: return list(S)
        out = []
        for k in kids: out += build(k)
        return out
    return build(frozenset(range(n)))

def positional(adj, order):
    n = len(order)
    return [[adj[order[a]][order[b]] for b in range(n)] for a in range(n)]

def cut(A, z, x, y): return A[z][x] != A[z][y]

def first_last_cutters(A, n):
    ps = [None] * n; ds = [None] * n
    for k in range(n - 1):
        c = [z for z in range(k) if cut(A, z, k, k + 1)]
        ps[k] = min(c) if c else -1
        c = [z for z in range(k + 2, n) if cut(A, z, k, k + 1)]
        ds[k] = max(c) if c else -1
    return ps, ds

def algo9(ps, ds, n):
    # dm.c second pass (with the out-of-range reads guarded)
    L2 = [0] * n; R2 = [0] * n
    pile = []
    for v in range(n - 1, -1, -1):
        d = ds[v - 1] if v >= 1 else -1
        if d != -1:
            L2[v] = v
            while pile and pile[-1] < d:
                L2[pile.pop()] = v
        else:
            pile.append(v)
    while pile: L2[pile.pop()] = 0
    for v in range(n):
        p = ps[v] if v < n - 1 else -1
        if p != -1:
            R2[v] = v
            while pile and pile[-1] > p:
                R2[pile.pop()] = v
        else:
            pile.append(v)
    while pile: R2[pile.pop()] = n - 1
    return L2, R2

def algo35(L2, R2, n):
    inF = lambda i, j: L2[j] <= i and j <= R2[i]
    SupR = [None] * n; SupL = [None] * n
    pile = [0]
    for i in range(1, n):
        while R2[pile[-1]] < i: pile.pop()
        SupR[i] = pile[-1]; pile.append(i)
    pile = [n - 1]
    for i in range(n - 2, -1, -1):
        while L2[pile[-1]] > i: pile.pop()
        SupL[i] = pile[-1]; pile.append(i)
    R = list(range(n)); R[0] = n - 1
    for k in range(n - 1, 0, -1):
        if inF(SupR[k], R[k]):
            R[SupR[k]] = max(R[k], R[SupR[k]])
    L = list(range(n)); L[n - 1] = 0
    for k in range(0, n - 1):
        if inF(L[k], SupL[k]):
            L[SupL[k]] = min(L[k], L[SupL[k]])
    return SupR, SupL, R, L

def algo6(L, R, n):
    tab = []
    for i in range(n):
        tab += [2 * L[i], 2 * i + 1, 2 * i, 2 * R[i] + 1]
    tab.sort()
    stack = []; out = []
    for a in tab:
        if a % 2 == 0: stack.append(a)
        else:
            s = stack.pop() // 2
            if not out or out[-1] != (s, a // 2):
                out.append((s, a // 2))
    return out

def check(n, trials):
    bad = 0
    for _ in range(trials):
        adj = rand_graph(n, random.choice([0.2, 0.4, 0.5, 0.6, 0.8]))
        order = factorizing_order(adj, n)
        A = positional(adj, order)
        ps, ds = first_last_cutters(A, n)
        F = {(i, j) for i in range(n) for j in range(i, n) if is_module(A, range(i, j + 1), n)}
        L2, R2 = algo9(ps, ds, n)
        gen_ok = all(((i, j) in F) == (L2[j] <= i and j <= R2[i]) for i in range(n) for j in range(i, n))
        SupR, SupL, R, L = algo35(L2, R2, n)
        Rc = [max(j for j in range(n) if (i, j) in F) for i in range(n)]
        Lc = [min(i for i in range(n) if (i, j) in F) for j in range(n)]
        SupR_spec = [None] + [max(i2 for i2 in range(i) if R2[i2] >= i) for i in range(1, n)]
        sup_ok = SupR == SupR_spec
        can_ok = (R == Rc and L == Lc)
        ov = lambda a, b: a[0] < b[0] <= a[1] < b[1] or b[0] < a[0] <= b[1] < a[1]
        strong = sorted(I for I in F if not any(ov(I, J) for J in F))
        out = sorted(set(algo6(L, R, n)))
        st_ok = out == strong
        if not (gen_ok and sup_ok and can_ok and st_ok):
            bad += 1
            if bad <= 3:
                print("BAD", gen_ok, sup_ok, can_ok, st_ok, "n=", n)
                print(" A edges", [(a, b) for a in range(n) for b in range(a + 1, n) if A[a][b]])
                print(" R", R, "Rc", Rc, "L", L, "Lc", Lc)
                print(" out", out, "strong", strong)
    return bad

if __name__ == "__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    for n in range(2, 9):
        print(n, "bad:", check(n, 300 if n < 8 else 80))
