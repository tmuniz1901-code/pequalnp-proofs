"""BK-RULE-COMPARE: branch depth under forcing alone vs forcing + 2-SAT closure, list 3-colouring. Standard library only.
State: a domain (set of allowed colours) per vertex. Refuted = some domain empty.
FORCING: a vertex with a single colour removes it from all neighbours (unit propagation), to fixpoint.
2SAT closure ("two-value elimination"): vertices with exactly 2 colours are Boolean variables; an edge between two such vertices sharing colour c gives the clause
  (not u=c or not v=c). Failed-literal closure of these implications: if assuming u=a propagates (through implications among 2-colour vertices) to a conflict,
  a is removed from u. Equivalent to transitive closure of the implication graph; 2-SAT unsatisfiable <=> some vertex loses both values. Alternated with forcing to fixpoint.
Depth (adaptive): D(state)=0 if the rule alone refutes; else 1+min over vertices v (domain size>1) of max over colours c in dom(v) of D(state with v=c).
Non-adaptive size: least d such that some set S of d vertices refutes under every colouring of S (each branch refuted by the rule alone)."""
import sys, itertools
from functools import lru_cache
def forcing(adj, dom):
    dom = list(dom); stack = [v for v in range(len(dom)) if len(dom[v]) == 1]
    while stack:
        v = stack.pop()
        if len(dom[v]) != 1: continue
        (c,) = dom[v]
        for u in adj[v]:
            if c in dom[u]:
                dom[u] = dom[u] - {c}
                if not dom[u]: return None
                if len(dom[u]) == 1: stack.append(u)
    return tuple(dom)
def twosat(adj, dom):
    """one pass of failed-literal closure over 2-colour vertices; returns (dom or None, changed)"""
    two = [v for v in range(len(dom)) if len(dom[v]) == 2]
    ts = set(two); dom = list(dom); changed = False
    def conflict(v, a):
        val = {v: a}; q = [v]
        while q:
            x = q.pop(); ax = val[x]
            for y in adj[x]:
                if y in ts and ax in dom[y]:
                    other = next(iter(dom[y] - {ax}))
                    if y in val:
                        if val[y] != other: return True
                    else: val[y] = other; q.append(y)
        return False
    for v in two:
        if len(dom[v]) != 2: continue
        for a in sorted(dom[v]):
            if conflict(v, a):
                dom[v] = dom[v] - {a}; changed = True
                if not dom[v]: return None, True
                break
        # recompute ts membership lazily: vertices that became singletons leave ts
        if len(dom[v]) != 2: ts.discard(v)
    return tuple(dom), changed
def closure(adj, dom, use2):
    while True:
        dom = forcing(adj, dom)
        if dom is None: return None
        if not use2: return dom
        dom, ch = twosat(adj, dom)
        if dom is None: return None
        if not ch: return dom
def depth(adj, dom0, use2, maxd=6):
    memo = {}
    def D(dom, lim):  # returns least depth <= lim or None
        dom = closure(adj, dom, use2)
        if dom is None: return 0
        if lim == 0: return None
        key = (dom, lim)
        if key in memo: return memo[key]
        best = None
        for v in range(len(dom)):
            if len(dom[v]) < 2: continue
            worst = 0
            for c in sorted(dom[v]):
                d2 = list(dom); d2[v] = frozenset([c])
                r = D(tuple(d2), (lim if best is None else best - 1) - 1)
                if r is None: worst = None; break
                worst = max(worst, r)
            if worst is not None and (best is None or worst + 1 < best): best = worst + 1
            if best == 1: break
        memo[key] = best
        return best
    for lim in range(maxd + 1):
        r = D(tuple(dom0), lim)
        if r is not None: return r
    return None
def depth_sym(adj, dom0, use2, maxd=6):
    """root branch fixes ONE colour only (colour-permutation symmetry of uniform 3-lists): 1 + min over v of D(v=0); 0 if refuted outright"""
    if closure(adj, tuple(dom0), use2) is None: return 0
    best = None
    for v in range(len(dom0)):
        d2 = list(dom0); d2[v] = frozenset([0])
        r = depth(adj, d2, use2, maxd)
        if r is not None and (best is None or r + 1 < best): best = r + 1
    return best
def depth_edge(adj, E, dom0, use2, maxd=6):
    """edge-rooted depth (the 'one edge fixed' convention, 6 colour pairs equivalent by S3): 0 if refuted outright, else 1 + min over edges uv of D(u=0,v=1), later levels branch on single vertices"""
    if closure(adj, tuple(dom0), use2) is None: return 0
    best = None
    for u, v in E:
        d2 = list(dom0); d2[u] = frozenset([0]); d2[v] = frozenset([1])
        r = depth(adj, d2, use2, maxd)
        if r is not None and (best is None or r + 1 < best): best = r + 1
    return best
def nonadaptive(adj, dom0, use2, maxd=5):
    n = len(dom0)
    for d in range(maxd + 1):
        for S in itertools.combinations(range(n), d):
            ok = True
            for cols in itertools.product(*[sorted(dom0[v]) for v in S]):
                dom = list(dom0)
                for v, c in zip(S, cols): dom[v] = frozenset([c])
                if closure(adj, tuple(dom), use2) is not None: ok = False; break
            if ok: return d
    return None
def mk(n, E):
    adj = [[] for _ in range(n)]
    for u, v in E: adj[u].append(v); adj[v].append(u)
    return adj
def k33():
    E = [(i, 3+j) for i in range(3) for j in range(3)]
    L = [frozenset(s) for s in ({0,1}, {0,2}, {1,2})]
    return 6, E, L + L
def parse(path):
    out = []
    for ln in open(path):
        ln = ln.split('#')[0].split()
        if ln: out.append((int(ln[0]), [tuple(map(int, e.split('-'))) for e in ln[1:]]))
    return out
def run_file(path, tag, nonad):
    """one row per graph: name | n m | adaptive f|f+2s | edge-rooted f|f+2s | (non-adaptive f|f+2s if nonad)"""
    rows = []; chg = []
    for i, (n, E) in enumerate(parse(path), 1):
        adj = mk(n, E); L = [frozenset({0, 1, 2})] * n
        a, b = depth(adj, L, False), depth(adj, L, True)
        g, h = depth_edge(adj, E, L, False), depth_edge(adj, E, L, True)
        c, d = (nonadaptive(adj, L, False), nonadaptive(adj, L, True)) if nonad else ('-', '-')
        name = '%s.%d' % (tag, i)
        rows.append('%s | %d %d | %s | %s | %s | %s | %s | %s' % (name, n, len(E), a, b, g, h, c, d))
        if (a, g, c) != (b, h, d): chg.append((name, 'adaptive %s->%s' % (a, b), 'edge-rooted %s->%s' % (g, h), 'nonadaptive %s->%s' % (c, d)))
    return rows, chg
if __name__ == '__main__' and len(sys.argv) > 1:
    path, tag, nonad = sys.argv[1], sys.argv[2], sys.argv[3] == '1'
    rows, chg = run_file(path, tag, nonad)
    open('res_%s.txt' % tag, 'w').write(chr(10).join(rows) + chr(10) + 'CHANGED: %r' % (chg,) + chr(10))
    sys.exit()
if __name__ == '__main__':
    out = []; P = lambda s: (print(s, flush=True), out.append(s))
    P('graph | n m | adaptive depth: forcing | forcing+2SAT | symmetric-root adaptive depth (first vertex one colour): forcing | forcing+2SAT | edge-rooted depth (one edge fixed, as in the reported data): forcing | forcing+2SAT | non-adaptive set size: forcing | forcing+2SAT')
    n, E, L = k33(); adj = mk(n, E)
    P('K33 two-colour lists {0,1},{0,2},{1,2} | 6 9 | %s | %s | %s | %s | %s | %s | %s | %s' % (depth(adj, L, False), depth(adj, L, True), '-', '-', '-', '-', nonadaptive(adj, L, False), nonadaptive(adj, L, True)))
    lines = open('../ns2/graphs.txt').read().split('\n'); cnt = {}; lose = []; tot = 0
    for ln in lines:
        if not ln.strip(): continue
        t = ln.split(); n = int(t[0]); E = [tuple(map(int, e.split('-'))) for e in t[1:]]
        cnt[n] = cnt.get(n, 0) + 1; name = 'G%d.%d' % (n, cnt[n]); adj = mk(n, E)
        L = [frozenset({0, 1, 2})] * n
        a, b = depth(adj, L, False), depth(adj, L, True)
        c, d = nonadaptive(adj, L, False), nonadaptive(adj, L, True)
        e, f = depth_sym(adj, L, False), depth_sym(adj, L, True)
        g, h = depth_edge(adj, E, L, False), depth_edge(adj, E, L, True)
        P('%s | %d %d | %s | %s | %s | %s | %s | %s | %s | %s' % (name, n, len(E), a, b, e, f, g, h, c, d)); tot += 1
        if (a, e, g, c) != (b, f, h, d): lose.append((name, 'adaptive %s->%s' % (a, b), 'edge-rooted %s->%s' % (g, h), 'sym %s->%s' % (e, f), 'nonadaptive %s->%s' % (c, d)))
    P('graphs: %d; graphs where the closure changes a depth: %d %s' % (tot, len(lose), lose))
    open('results.txt', 'w').write('\n'.join(out) + '\n')
