"""ADAPTIVE-DEPTH-2-WITNESS: G14.6 (edge list embedded). Standard library only; run: python witness.py
Test T(G, e, k): fix the colours of starting edge e=(u,v) (colours 0,1; the 6 ordered pairs are equivalent under colour permutation),
forcing (single-colour unit propagation, to fixpoint; empty list refutes), then k further rounds, each: pick ONE vertex freely (any strategy),
branch over its remaining colours, forcing after the choice. T succeeds iff some strategy refutes every branch within k rounds.
Reading R1: the edge fix is level 1 and one vertex branch is level 2 (k=1)  [matches 'edge-rooted depth 2' in our tables].
Reading R2: the edge fix is free, then vertex levels 1 and 2 (k=2)."""
import itertools
G146 = [(0,10),(0,11),(0,12),(0,13),(1,7),(1,9),(1,11),(1,13),(2,6),(2,8),(2,10),(2,12),(3,6),(3,7),(3,12),(3,13),(4,5),(4,9),(4,10),(4,13),(5,8),(5,11),(5,12),(6,9),(6,11),(7,8),(7,10),(8,9)]
W16 = [tuple(map(int, t.split('-'))) for t in '0-3 0-13 0-15 1-3 1-12 1-14 2-3 2-10 2-11 4-8 4-9 4-14 4-15 5-8 5-9 5-10 5-11 6-7 6-9 6-13 6-14 7-8 7-12 7-15 8-13 9-12 10-13 10-15 11-12 11-14'.split()]
def setup(edges, nn):
    global E, n, adj
    E = edges; n = nn
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
def colourable(n, E):
    ad = [[] for _ in range(n)]
    for a, b in E: ad[a].append(b); ad[b].append(a)
    col = [-1]*n
    def go(i):
        if i == n: return True
        for c in range(3):
            if all(col[j] != c for j in ad[i]): col[i] = c
            else: continue
            if go(i+1): return True
        col[i] = -1; return False
    return go(0)
def forcing(dom):
    dom = list(dom); st = [v for v in range(n) if len(dom[v]) == 1]
    while st:
        v = st.pop()
        if len(dom[v]) != 1: continue
        (c,) = dom[v]
        for u in adj[v]:
            if c in dom[u]:
                dom[u] = dom[u] - {c}
                if not dom[u]: return None
                if len(dom[u]) == 1: st.append(u)
    return tuple(dom)
def refutes(dom, k):
    """True iff some strategy refutes all branches within k vertex-branching rounds"""
    d = forcing(dom)
    if d is None: return True
    if k == 0: return False
    return any(all(refutes(d[:v] + (frozenset([c]),) + d[v+1:], k-1) for c in d[v]) for v in range(n) if len(d[v]) > 1)
def start(e):
    d = [frozenset({0, 1, 2})]*n; d[e[0]] = frozenset({0}); d[e[1]] = frozenset({1}); return tuple(d)
def report(name, edges, nn):
    setup(edges, nn)
    deg = [len(a) for a in adj]
    print('=== %s: n=%d m=%d degrees min=%d max=%d' % (name, n, len(E), min(deg), max(deg)))
    print('(a) triangle-free:', not any(adj[a] & adj[b] for a, b in E), '| max degree <= 4:', max(deg) <= 4, '| min degree >= 3:', min(deg) >= 3)
    print('(b) not 3-colourable:', not colourable(n, E))
    ec = all(colourable(n, E[:i]+E[i+1:]) for i in range(len(E)))
    def drop(v):
        m = {u: i for i, u in enumerate(x for x in range(n) if x != v)}
        return n-1, [(m[a], m[b]) for a, b in E if v not in (a, b)]
    vc = all(colourable(*drop(v)) for v in range(n))
    print('(c) edge-critical:', ec, '| vertex-critical:', vc)
    print('(d) per starting edge (6 colour pairs equivalent by symmetry), strategies chosen freely:')
    for k, lab in ((1, 'R1 edge fix + 1 free vertex branch'), (2, 'R2 edge fix + 2 free vertex branches'), (3, 'edge fix + 3 free vertex branches')):
        fail = [e for e in E if not refutes(start(e), k)]
        print('   %s: fails from %d of %d edges %s' % (lab, len(fail), len(E), fail if len(fail) <= 6 else ''))
if __name__ == '__main__':
    report('G14.6', G146, 14)
    report('W16 (n=16 graph T16.208 of the census list)', W16, 16)
