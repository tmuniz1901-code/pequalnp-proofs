"""eng census10 stage C: for every 4-critical graph on 10 vertices: AIP^3 and AIP^4 on the full unpruned
systems (F_2, then F_3, then exact integer lattice test), and whether 4-consistency refutes it."""
import sys, json, time, copy
from multiprocessing import Pool
sys.path.insert(0, '../../moser_k4'); sys.path.insert(0, '../../../eng_cohom')
from aip4_moser import build, mod2_cert, check
from modp import modp_cert
from zaff import family, kcons, int_feasible

def aip(n, E, k):
    H, var, eqs, rows = build(n, E, k)
    y = mod2_cert(rows)
    if y: return 'fail(mod2:%d)' % len(y)
    y = modp_cert(len(var), rows, 3)
    if y: return 'fail(mod3:%d)' % len(y)
    return 'PASS' if int_feasible(len(var), rows) else 'fail(Z)'

def one(E):
    t = time.time(); n = 10; E = sorted(tuple(e) for e in E)
    a3 = aip(n, E, 3)
    a4 = aip(n, E, 4) if a3 == 'PASS' else 'fail(k3)'
    H = kcons(family(n, E, 4), n, 4)
    return {'edges': E, 'm': len(E), 'AIP3': a3, 'AIP4': a4, 'cons4_refutes': not H[()], 'sec': round(time.time() - t)}

if __name__ == '__main__':
    G = json.load(open('crit10.json'))
    res = []
    with Pool(10) as p:
        for r in p.imap_unordered(one, G):
            res.append(r)
            print(r['m'], r['AIP3'], r['AIP4'], 'cons4_refutes' if r['cons4_refutes'] else 'cons4_survives', r['sec'], 's', r['edges'], flush=True)
    json.dump(res, open('census10.json', 'w'))
    import collections
    print('graphs', len(res), 'AIP3 pass', sum(r['AIP3'] == 'PASS' for r in res), 'AIP4 pass', sum(r['AIP4'] == 'PASS' for r in res),
          '4-consistency refutes', sum(r['cons4_refutes'] for r in res), flush=True)
