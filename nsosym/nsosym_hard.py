"""Hard rows: graphs where plain degree 1 may fail. Reads ns2/results.txt (edge lists), adds circulants and controls.
Standard library only. Usage: python nsosym_hard.py  (appends to results.txt)"""
import re, itertools, time
from nsosym import *
def load():
    g = {}; name = None
    for line in open('../ns2/results.txt'):
        m = re.match(r'(G\d+\.\d+)\s+n=(\d+).*least_degree=(\S+)', line)
        if m: name = m.group(1); n = int(m.group(2)); ld = m.group(3); continue
        m = re.match(r'\s+edges: (.*)', line)
        if m and name:
            g[name] = (n, [tuple(map(int, e.split('-'))) for e in m.group(1).split()], ld); name = None
    return g
def circ(n, S): return (n, sortedE({(i, (i+s) % n) for i in range(n) for s in S}))
def main2():
    g = load(); rows = []
    for k, (n, E, ld) in g.items():
        if ld == '>2' or k == 'G12.2':
            rows.append((k + ('[Chvatal]' if k == 'G12.2' else '[ns2 GF(2) least_degree>2]'), n, E))
    rows.append(('C7(1,2)',) + circ(7, [1, 2]))
    rows.append(('C8(1,4)',) + circ(8, [1, 4]))          # Wagner/Moebius ladder (3-col)
    rows.append(('C9(1,3)',) + circ(9, [1, 3]))
    rows.append(('C10(1,2)',) + circ(10, [1, 2]))
    n, E, _ = g['G13.5']
    rows.append(('G13.5-edge0 (control)', n, E[1:]))
    rows.append(('G13.5-vertex0 (control)', n-1, [(u-1, v-1) for u, v in E if 0 not in (u, v)]))
    n, E, _ = g['G14.6']
    rows.append(('G14.6-vertex0 (control)', n-1, [(u-1, v-1) for u, v in E if 0 not in (u, v)]))
    n, E, _ = g['G12.2']
    rows.append(('Chvatal-vertex0 (control)', n-1, [(u-1, v-1) for u, v in E if 0 not in (u, v)]))
    n, E, _ = g['G13.6']
    rows.append(('G13.6-edge0 (control)', n, E[1:]))
    out = ['', 'HARD ROWS (plain degree 1 may fail); columns as above; extra = every vertex / every edge check']
    bad = []
    for name, n, E in rows:
        t = time.time()
        col = colourable(n, E)
        a, b, c, d, e = variants(n, E)
        allv = all(refuted(n, E, [(v, 1)]) == all(refuted(n, E, [(v, x)]) for x in CR) for v in range(n))
        alle = all(refuted(n, E, [(u, 1), (v, W)]) == all(refuted(n, E, [(u, x), (v, y)]) for x in CR for y in CR if x != y) for u, v in E)
        # also: does fixing differ from plain at some vertex/edge?
        fixv = [v for v in range(n) if refuted(n, E, [(v, 1)])]
        ok = b == c and d == e and allv and alle
        if not ok: bad.append(name)
        s = '%s n=%d m=%d %s | %s %s %s %s %s | %s %s | %s | vertices whose fix refutes: %d/%d | %.0fs' % (
            name, n, len(E), '3col' if col else 'non3col', a, b, c, d, e, b == c, d == e, allv and alle, len(fixv), n, time.time()-t)
        print(s, flush=True); out.append(s)
    out.append('HARD VERDICT: ' + ('AGREE on all hard rows' if not bad else 'COUNTEREXAMPLES: %s' % bad))
    open('results.txt', 'a').write('\n'.join(out) + '\n')
main2()
