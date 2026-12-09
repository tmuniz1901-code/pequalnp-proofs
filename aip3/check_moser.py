"""eng: standalone check that the level-3 all-triples affine integer system (AIP^3) for 3-colouring the
Moser spindle HAS an integer solution. Standard library only.
Graph (7 vertices, 11 edges): 01 02 12 13 23 04 05 45 46 56 36 (apex 0, tips 3 and 6).
Variables: x(S,f) for every vertex set S, |S| <= 3, and every proper f: S -> {0,1,2} (all proper partial maps).
Equations: x(empty) = 1; for |S| <= 2, v not in S, g proper on S: sum_c x(S+v, g+(v->c)) = x(S,g),
the sum over the colours c that keep the map proper.
moser_solution.json: {"u v w": {"c1c2c3": value}} (vertices in increasing order, colours in the same order);
missing entries are 0. Usage: python check_moser.py"""
import itertools, json
n = 7
E = {(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5),(4,6),(5,6),(3,6)}
def proper(S, f):
    return all(not ((S[i], S[j]) in E and f[i] == f[j]) for i in range(len(S)) for j in range(i + 1, len(S)))
maps = {S: [f for f in itertools.product(range(3), repeat=len(S)) if proper(S, f)]
        for r in range(4) for S in itertools.combinations(range(n), r)}
raw = json.load(open('moser_solution.json'))
x = {}
for Sk, d in raw.items():
    S = tuple(int(t) for t in Sk.split()) if Sk.strip() else ()
    for fk, val in d.items():
        f = tuple(int(ch) for ch in fk)
        assert S in maps and f in maps[S], ('not a variable', S, f)
        x[(S, f)] = val
X = lambda S, f: x.get((S, f), 0)
neq = 0; bad = 0
assert X((), ()) == 1; neq += 1
for S in maps:
    if len(S) > 2: continue
    for v in range(n):
        if v in S: continue
        T = tuple(sorted(S + (v,))); pos = [T.index(u) for u in S]
        for g in maps[S]:
            s = sum(X(T, f) for f in maps[T] if tuple(f[p] for p in pos) == g)
            neq += 1
            if s != X(S, g): bad += 1
nvar = sum(len(v) for v in maps.values())
print('variables', nvar, {r: sum(len(maps[S]) for S in maps if len(S) == r) for r in range(4)},
      'equations', neq, 'violated', bad, 'nonzero entries', sum(1 for v in x.values() if v),
      'max |x|', max(abs(v) for v in x.values()))
print('vertex part:', {S[0]: [f[0] for f in maps[S] if X(S, f)] for S in maps if len(S) == 1})
print('INTEGER SOLUTION OK' if bad == 0 else 'NOT A SOLUTION')
