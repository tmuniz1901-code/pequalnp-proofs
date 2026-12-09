"""eng: standalone exact check that a graph's level-k all-subsets affine integer system (AIP^k) for 3-colouring
has the integer solution stored in a JSON file. Standard library only.
JSON: {"n": vertices, "edges": [[u,v],...], "k": level, "solution": {"u v w": {"c1c2c3": value}}}
(vertex sets in increasing order, colours in the same order; missing entries are 0).
System: variables x(S,f) for every S with |S| <= k and every proper f: S -> {0,1,2} (no pruning).
Equations: x(empty) = 1; for |S| <= k-1, v not in S, g proper on S: sum_c x(S+v, g+(v->c)) = x(S,g),
the sum over the colours c that keep the map proper.
Also checks by brute force that the graph is not 3-colourable and that deleting any edge makes it
3-colourable (4-critical). Usage: python check_aip_solution.py g10_solution.json"""
import itertools, json, sys
d = json.load(open(sys.argv[1]))
n, k = d['n'], d['k']; E = {tuple(sorted(e)) for e in d['edges']}
def col3(Es):
    return any(all(c[u] != c[v] for u, v in Es) for c in itertools.product(range(3), repeat=n))
print('3-colourable:', col3(E), '| every edge-deletion 3-colourable:', all(col3(E - {e}) for e in E))
def proper(S, f):
    return all(not ((S[i], S[j]) in E and f[i] == f[j]) for i in range(len(S)) for j in range(i + 1, len(S)))
maps = {S: [f for f in itertools.product(range(3), repeat=len(S)) if proper(S, f)]
        for r in range(k + 1) for S in itertools.combinations(range(n), r)}
x = {}
for Sk, dd in d['solution'].items():
    S = tuple(int(t) for t in Sk.split()) if Sk.strip() else ()
    for fk, val in dd.items():
        f = tuple(int(ch) for ch in fk)
        assert S in maps and f in maps[S], ('not a variable', S, f)
        x[(S, f)] = val
X = lambda S, f: x.get((S, f), 0)
neq, bad = 1, 0
assert X((), ()) == 1
for S in maps:
    if len(S) >= k: continue
    for v in range(n):
        if v in S: continue
        T = tuple(sorted(S + (v,))); pos = [T.index(u) for u in S]
        for g in maps[S]:
            neq += 1
            if sum(X(T, f) for f in maps[T] if tuple(f[p] for p in pos) == g) != X(S, g): bad += 1
print('vertices', n, 'edges', len(E), 'k', k, 'variables', sum(len(v) for v in maps.values()),
      'equations', neq, 'violated', bad, 'nonzero', sum(1 for v in x.values() if v), 'max |x|', max(abs(v) for v in x.values()))
print('INTEGER SOLUTION OK' if bad == 0 else 'NOT A SOLUTION')
