"""eng census10 stage A: all graphs on 8 vertices (12346, regenerated), then every 9-vertex graph with
min degree >= 2 that is 3-colourable, up to isomorphism -> bases9.json (adjacency bitmasks)."""
import sys, time, json
sys.path.insert(0, '../enum')
from enum_crit import Classes, extend, col3
t0 = time.time()
levels = {1: [(0,)]}
for n in range(1, 8):
    C = Classes()
    for adj in levels[n]:
        for N in range(1 << n): C.add(n + 1, extend(n, adj, N))
    levels[n + 1] = C.graphs()
print('graphs on 8 vertices', len(levels[8]), '%.0fs' % (time.time() - t0), flush=True)
C = Classes(); cand = 0
for i, adj in enumerate(levels[8]):
    for N in range(1 << 8):
        if bin(N).count('1') < 2: continue
        g = extend(8, adj, N)
        if min(bin(a).count('1') for a in g) < 2: continue
        if not col3(9, g): continue
        cand += 1
        C.add(9, g)
    if i % 1000 == 0: print(i, 'candidates', cand, 'classes', C.count, '%.0fs' % (time.time() - t0), flush=True)
print('9-vertex bases (min degree >= 2, 3-colourable):', C.count, 'from', cand, 'candidates', '%.0fs' % (time.time() - t0), flush=True)
json.dump([list(g) for g in C.graphs()], open('bases9.json', 'w'))
