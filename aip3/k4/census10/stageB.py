"""eng census10 stage B: every 4-critical graph G on 10 vertices is H + v with v a vertex of minimum degree d
(3 <= d), H = G - v on 9 vertices, 3-colourable, min degree >= d-1 >= 2, |N(v)| = d, and every vertex of H
outside N(v) has degree >= d. Extend every base from stage A accordingly, keep the 4-critical ones,
dedupe up to isomorphism -> crit10.json."""
import sys, json, time, itertools
from multiprocessing import Pool
sys.path.insert(0, '../enum')
from enum_crit import Classes, extend, col3, critical4

def work(chunk):
    found = []; tested = 0
    for adj in chunk:
        deg = [bin(a).count('1') for a in adj]
        for d in range(3, 10):
            if min(deg) < d - 1: break
            must = [u for u in range(9) if deg[u] == d - 1]
            if len(must) > d: continue
            rest = [u for u in range(9) if deg[u] >= d]
            for extra in itertools.combinations(rest, d - len(must)):
                N = 0
                for u in must: N |= 1 << u
                for u in extra: N |= 1 << u
                g = extend(9, adj, N)
                tested += 1
                if critical4(10, g): found.append(g)
    return found, tested

if __name__ == '__main__':
    t0 = time.time()
    bases = [tuple(g) for g in json.load(open('bases9.json'))]
    print('bases', len(bases), flush=True)
    chunks = [bases[i::48] for i in range(48)]
    C = Classes(); tested = 0; raw = 0
    with Pool(10) as p:
        for k, (found, t) in enumerate(p.imap_unordered(work, chunks)):
            tested += t; raw += len(found)
            for g in found: C.add(10, g)
            print('chunk', k, 'tested', tested, 'raw hits', raw, 'classes', C.count, '%.0fs' % (time.time() - t0), flush=True)
    out = [[(u, w) for u in range(10) for w in range(u + 1, 10) if g[u] >> w & 1] for g in C.graphs()]
    json.dump(out, open('crit10.json', 'w'))
    print('4-critical graphs on 10 vertices:', C.count, 'candidates tested', tested, '%.0fs' % (time.time() - t0), flush=True)
