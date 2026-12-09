"""eng: AIP^4 (full, unpruned) on every 4-critical graph with at most 9 vertices (exhaustive list).
Uses enum_crit.py (enumeration) and ../../moser_k4/aip4_moser.py (system builder, F_2 elimination)."""
import json, sys, time
sys.path.insert(0, '../../moser_k4')
from enum_crit import Classes, extend, critical4
from aip4_moser import build, mod2_cert, check
# 4-critical graphs on 4..7 vertices by the same extension (graphs on n-1 vertices regenerated)
levels = {1: [(0,)]}
for n in range(1, 6):
    C = Classes()
    for adj in levels[n]:
        for N in range(1 << n): C.add(n + 1, extend(n, adj, N))
    levels[n + 1] = C.graphs()
crit = {}
for n in range(4, 8):
    C = Classes()
    for adj in levels[n - 1]:
        for N in range(1 << (n - 1)):
            if bin(N).count('1') < 3: continue
            g = extend(n - 1, adj, N)
            if min(bin(a).count('1') for a in g) < 3: continue
            if critical4(n, g): C.add(n, g)
    crit[n] = [[(u, w) for u in range(n) for w in range(u + 1, n) if g[u] >> w & 1] for g in C.graphs()]
d = json.load(open('crit_8_9.json'))
for n in (8, 9): crit[n] = [[tuple(e) for e in E] for E in d[str(n)]]
print({n: len(v) for n, v in crit.items()})
allfail = True
for n in sorted(crit):
    for E in crit[n]:
        H, var, eqs, rows = build(n, sorted(E), 4)
        y = mod2_cert(rows)
        res = 'fails mod 2 (%d eqs)' % len(y) if y else 'FEASIBLE MOD 2'
        if not y: allfail = False
        if y: assert check(rows, y) == (True, 1)
        print(n, len(E), res, E, flush=True)
print('every 4-critical graph on at most 9 vertices fails AIP^4:', allfail)
