"""Brute-force check: does the pivot rule of dm.c (Raffiner) preserve the
MFPO property for *every* MFPO ordered partition with a centre, or only for
reachable ones?"""
import itertools, random, sys

def modules(n, adj):
    mods = []
    for mask in range(1, 1 << n):
        S = [v for v in range(n) if mask >> v & 1]
        ok = True
        for z in range(n):
            if mask >> z & 1: continue
            vals = {adj[x][z] for x in S}
            if len(vals) > 1: ok = False; break
        if ok: mods.append(mask)
    return mods

def overlap(a, b):
    return (a & b) and (a & ~b) and (b & ~a)

def strong(n, adj):
    ms = modules(n, adj)
    return [m for m in ms if not any(overlap(m, k) for k in ms)]

def part_index(parts, n):
    idx = [None] * n
    for i, P in enumerate(parts):
        for v in P: idx[v] = i
    return idx

def is_mfpo(parts, n, strongs):
    idx = part_index(parts, n)
    for A in strongs:
        for B in strongs:
            if A & B: continue
            As = [v for v in range(n) if A >> v & 1]
            Bs = [v for v in range(n) if B >> v & 1]
            fwd = any(idx[a] < idx[b] for a in As for b in Bs)
            bwd = any(idx[b] < idx[a] for a in As for b in Bs)
            if fwd and bwd: return False
    return True

def pivot_rule(parts, c, p, adj):
    """dm.c Raffiner: for each part X != part(p), split by N(p);
    neighbours go LEFT iff X lies strictly between c and p, else RIGHT."""
    idx = {v: i for i, P in enumerate(parts) for v in P}
    ip, ic = idx[p], idx[c]
    out = []
    for i, X in enumerate(parts):
        if i == ip:
            out.append(X); continue
        N = [x for x in X if adj[p][x]]
        Nb = [x for x in X if not adj[p][x]]
        if not N or not Nb:
            out.append(X); continue
        between = (ic < i < ip) or (ip < i < ic)
        if between: out += [N, Nb]
        else: out += [Nb, N]
    return out

def ordered_partitions(vs):
    """all ordered set partitions of list vs"""
    if not vs:
        yield []; return
    n = len(vs)
    for k in range(1, n + 1):
        for labels in itertools.product(range(k), repeat=n):
            if set(labels) != set(range(k)): continue
            yield [[v for v, l in zip(vs, labels) if l == j] for j in range(k)]

def rand_graph(n, p):
    adj = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if random.random() < p: adj[i][j] = adj[j][i] = True
    return adj

def check_all(n, trials):
    bad = 0
    for _ in range(trials):
        adj = rand_graph(n, random.choice([0.3, 0.5, 0.7]))
        st = strong(n, adj)
        for c in range(n):
            left = [v for v in range(n) if v != c and not adj[c][v]]
            right = [v for v in range(n) if adj[c][v]]
            for L in ordered_partitions(left):
                for R in ordered_partitions(right):
                    parts = L + [[c]] + R
                    if not is_mfpo(parts, n, st): continue
                    for p in range(n):
                        new = pivot_rule(parts, c, p, adj)
                        if not is_mfpo(new, n, st):
                            bad += 1
                            if bad <= 3:
                                print("COUNTEREXAMPLE n=%d c=%d p=%d" % (n, c, p))
                                print(" edges", [(i, j) for i in range(n) for j in range(i+1, n) if adj[i][j]])
                                print(" before", parts, "\n after ", new)
    return bad

if __name__ == "__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    for n in (4, 5, 6):
        print(n, "bad:", check_all(n, 40 if n < 6 else 8))

def inv_J(parts, c, n, strongs):
    """no strong module avoiding c overlaps a part"""
    masks = [sum(1 << v for v in P) for P in parts]
    for M in strongs:
        if M >> c & 1: continue
        for P in masks:
            if overlap(M, P): return False
    return True

def check_J(n, trials):
    bad = 0; tested = 0
    for _ in range(trials):
        adj = rand_graph(n, random.choice([0.3, 0.5, 0.7]))
        st = strong(n, adj)
        for c in range(n):
            left = [v for v in range(n) if v != c and not adj[c][v]]
            right = [v for v in range(n) if adj[c][v]]
            for L in ordered_partitions(left):
                for R in ordered_partitions(right):
                    parts = L + [[c]] + R
                    if not (is_mfpo(parts, n, st) and inv_J(parts, c, n, st)): continue
                    for p in range(n):
                        tested += 1
                        new = pivot_rule(parts, c, p, adj)
                        okm = is_mfpo(new, n, st); okj = inv_J(new, c, n, st)
                        if not (okm and okj):
                            bad += 1
                            if bad <= 3:
                                print("CE n=%d c=%d p=%d mfpo=%s J=%s" % (n, c, p, okm, okj))
                                print(" edges", [(i, j) for i in range(n) for j in range(i+1, n) if adj[i][j]])
                                print(" before", parts, "\n after ", new)
    return bad, tested
