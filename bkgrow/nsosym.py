"""NSO-SYM: check that, for degree-1 Nullstellensatz over GF(4) on 3-colouring,
vertex-branch (x_v in {1,w,w^2}) == vertex-fix (x_v=1), and edge-branch (6 proper pairs) == edge-fix (x_u=1,x_v=w).
GF(4) = {0,1,2=w,3=w^2}, w^2=w+1; add = XOR. Standard library only.
System: f_v = x_v^3+1, g_uv = x_u^2+x_u x_v+x_v^2; multipliers of degree <=1; 1 in the span?
"""
import itertools, random, sys
MUL = [[0]*4 for _ in range(4)]
def _m(a, b):
    r = 0
    for i in range(2):
        if b >> i & 1: r ^= a << i
    if r & 4: r ^= 7          # reduce modulo w^2+w+1
    return r
for a in range(4):
    for b in range(4): MUL[a][b] = _m(a, b)
INV = {1: 1, 2: 3, 3: 2}
W, W2 = 2, 3
def padd(p, q):
    r = dict(p)
    for k, c in q.items():
        c ^= r.get(k, 0)
        if c: r[k] = c
        else: r.pop(k, None)
    return r
def pmulmono(p, m):  # m: tuple of var indices
    return {tuple(sorted(k + m)): c for k, c in p.items()}
def gens(n, E, extra):
    G = []
    for v in range(n): G.append({(v, v, v): 1, (): 1})
    for u, v in E: G.append({(u, u): 1, (u, v): 1, (v, v): 1})
    for (v, c) in extra: G.append({(v,): 1, (): c})   # x_v + c  (char 2: minus = plus)
    return G
def refuted(n, E, extra, d=1):
    monos = [()] + [(i,) for i in range(n)] if d == 1 else [()]
    order = lambda k: (len(k), k)
    basis = {}   # pivot monomial -> poly with leading coeff 1
    def reduce(p):
        p = dict(p)
        while p:
            lead = max(p, key=order)
            b = basis.get(lead)
            if b is None: return p, lead
            c = p[lead]
            p = padd(p, {k: MUL[c][x] for k, x in b.items()})
        return p, None
    for g in gens(n, E, extra):
        for m in monos:
            p, lead = reduce(pmulmono(g, m))
            if lead is not None:
                iv = INV[p[lead]]
                basis[lead] = {k: MUL[iv][x] for k, x in p.items()}
    p, lead = reduce({(): 1})
    return lead is None
CR = [1, W, W2]
def variants(n, E, v=0, e=None):
    e = e or E[0]
    a = refuted(n, E, [])
    b = refuted(n, E, [(v, 1)])
    c = all(refuted(n, E, [(v, x)]) for x in CR)
    d = refuted(n, E, [(e[0], 1), (e[1], W)])
    ee = all(refuted(n, E, [(e[0], x), (e[1], y)]) for x in CR for y in CR if x != y)
    return a, b, c, d, ee
def colourable(n, E):
    adj = [[] for _ in range(n)]
    for u, v in E: adj[u].append(v); adj[v].append(u)
    col = [-1]*n
    def go(i):
        if i == n: return True
        for c in range(3):
            if all(col[j] != c for j in adj[i]):
                col[i] = c
                if go(i+1): return True
        col[i] = -1
        return False
    return go(0)
def named():
    G = {}
    G['K4'] = (4, list(itertools.combinations(range(4), 2)))
    def wheel(k): return (k+1, [(i, (i+1) % k) for i in range(k)] + [(i, k) for i in range(k)])
    G['W5'] = wheel(5); G['W7'] = wheel(7)
    G['C5'] = (5, [(i, (i+1) % 5) for i in range(5)])
    # Groetzsch: C5 outer 0-4, copies 5-9 (u_i adjacent to neighbours of i), hub 10
    E = [(i, (i+1) % 5) for i in range(5)]
    for i in range(5):
        E += [(5+i, (i+1) % 5), (5+i, (i-1) % 5), (5+i, 10)]
    G['Groetzsch'] = (11, E)
    return G
def sortedE(E): return sorted(tuple(sorted(x)) for x in E)
def main():
    random.seed(20261209)
    graphs = [(k, n, sortedE(E)) for k, (n, E) in named().items()]
    rnd = random.Random(4)
    ps = [0.3, 0.4, 0.5, 0.6, 0.7]
    i = 0
    while len(graphs) < 20:
        n = rnd.randint(6, 11); p = ps[i % 5]; i += 1
        E = [(u, v) for u, v in itertools.combinations(range(n), 2) if rnd.random() < p]
        if E: graphs.append(('G(%d,%.1f)#%d' % (n, p, i), n, E))
    out = []; bad = None; nc = nn = 0
    out.append('name n m 3col | (a)plain (b)vfix (c)vbranch (d)efix (e)ebranch | b==c d==e | all-vertices/all-edges check')
    for name, n, E in graphs:
        col = colourable(n, E)
        if col: nc += 1
        else: nn += 1
        a, b, c, d, e = variants(n, E)
        # extra: every vertex and every edge
        allv = all(refuted(n, E, [(v, 1)]) == all(refuted(n, E, [(v, x)]) for x in CR) for v in range(n))
        alle = all(refuted(n, E, [(u, 1), (v, W)]) == all(refuted(n, E, [(u, x), (v, y)]) for x in CR for y in CR if x != y) for u, v in E)
        ok = (b == c and d == e and allv and alle)
        if not ok and bad is None: bad = (name, n, E, a, b, c, d, e)
        out.append('%s n=%d m=%d %s | %s %s %s %s %s | %s %s | %s' % (name, n, len(E), '3col' if col else 'non3col', a, b, c, d, e, b == c, d == e, allv and alle))
    out.append('3-colourable: %d, non-3-colourable: %d' % (nc, nn))
    out.append('VERDICT: ' + ('AGREE on all 20 graphs' if bad is None else 'COUNTEREXAMPLE %r' % (bad,)))
    s = '\n'.join(out); print(s)
    open('results.txt', 'w').write(s + '\n')
if __name__ == "__main__": main()
