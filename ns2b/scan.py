"""NS2-SCAN (d0ec19479a7b): degree-1 then degree-2 GF(2) Nullstellensatz test (ns2.py, the NS2-CHECK
Bayer system: x_v^3+1 per vertex, x_u^2+x_u x_v+x_v^2 per edge, multipliers of degree <= d) on every
graph of the census files given, i.e. every connected non-3-colourable triangle-free max-degree-4 graph.

usage: python scan.py <out.txt> <n>:<file> ...      (file lines: "n u-v u-v ... # ..." from gen.exe dump)
Writes per graph: n, m, degrees, vertex-/edge-criticality, degree-1 result, degree-2 result (only for
degree-1 passes), and the certificates found at degree 2 (each multiplied out and checked to equal 1).
"""
import sys, time
from multiprocessing import Pool
import ns2

def critical_v(n, E):
    for v in range(n):
        rest = [u for u in range(n) if u != v]
        pos = {u: i for i, u in enumerate(rest)}
        if not ns2.col3(n - 1, [(pos[a], pos[b]) for a, b in E if v not in (a, b)]): return False
    return True

def critical_e(n, E):
    return all(ns2.col3(n, E[:i] + E[i + 1:]) for i in range(len(E)))

def work(item):
    name, n, E = item
    assert ns2.triangle_free(n, E) and not ns2.col3(n, E)
    deg = sorted((sum(1 for e in E if v in e) for v in range(n)), reverse=True)
    r = {'name': name, 'n': n, 'E': E, 'deg': ''.join(map(str, deg)),
         'vcrit': critical_v(n, E), 'ecrit': critical_e(n, E)}
    c1 = ns2.ns_cert(n, E, 1)
    ok1 = ns2.ns_rows(n, E, 1)[0]
    assert ok1 == (c1 is not None)
    if c1 is not None:
        assert ns2.verify(n, E, c1)
    r['d1'] = c1 is not None
    if c1 is None:
        c2 = ns2.ns_cert(n, E, 2)
        ok2, k, neq, rk = ns2.ns_rows(n, E, 2)
        assert ok2 == (c2 is not None)
        r['d2'] = c2 is not None
        r['d2stats'] = (k, neq, rk)
        if c2 is not None:
            assert ns2.verify(n, E, c2)
            r['cert2'] = ns2.fmt_cert(c2)
    return r

def load(spec):
    n, fn = spec.split(':', 1)
    out = []
    for k, line in enumerate(open(fn)):
        p = line.split('#')[0].split()
        if not p: continue
        assert int(p[0]) == int(n)
        out.append(('G%s.%d' % (n, k + 1), int(n), [tuple(map(int, x.split('-'))) for x in p[1:]]))
    return out

if __name__ == '__main__':
    t0 = time.time()
    items = []
    for spec in sys.argv[2:]: items += load(spec)
    with Pool(int(__import__('os').environ.get('NSJOBS', '12'))) as pool:
        res = pool.map(work, items, chunksize=4)
    lines = []
    per = {}
    for r in res:
        key = r['n']
        s = per.setdefault(key, {'graphs': 0, 'vcrit': 0, 'ecrit': 0, 'd1pass': 0, 'd1pass_vcrit': 0,
                                 'd1pass_ecrit': 0, 'd2ref': 0, 'd2not': 0})
        s['graphs'] += 1; s['vcrit'] += r['vcrit']; s['ecrit'] += r['ecrit']
        if not r['d1']:
            s['d1pass'] += 1; s['d1pass_vcrit'] += r['vcrit']; s['d1pass_ecrit'] += r['ecrit']
            s['d2ref' if r['d2'] else 'd2not'] += 1
        tag = ('degree-1 refutes' if r['d1'] else
               'degree-1 passes; degree-2 %s (%d unknowns, %d equations, rank %d)' % ((
                   ('REFUTES' if r['d2'] else 'does not refute'),) + r['d2stats']))
        lines.append('%s n=%d m=%d degrees=%s %s %s: %s' % (
            r['name'], r['n'], len(r['E']), r['deg'], 'vertex-critical' if r['vcrit'] else 'not-vertex-critical',
            'edge-critical' if r['ecrit'] else 'not-edge-critical', tag))
        if not r['d1']:
            lines.append('    edges: ' + ' '.join('%d-%d' % e for e in r['E']))
        if r.get('cert2'):
            lines += ['    ' + l for l in r['cert2']]
    summ = ['per n: graphs | vertex-critical | edge-critical | degree-1 passes (tried at degree 2) '
            '[of them edge-critical] | degree-2 refuted | degree-2 not refuted']
    for n in sorted(per):
        s = per[n]
        summ.append('n=%d: %d | %d | %d | %d [%d] | %d | %d' % (n, s['graphs'], s['vcrit'], s['ecrit'], s['d1pass'],
                                                         s['d1pass_ecrit'], s['d2ref'], s['d2not']))
    summ.append('time %.0fs' % (time.time() - t0))
    open(sys.argv[1], 'w').write('\n'.join(summ + [''] + lines) + '\n')
    print('\n'.join(summ))
