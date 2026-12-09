"""Bonus: degree-3 test for the graphs with no certificate at degree <= 2."""
import sys
sys.argv = ['ns2.py']
import ns2
out = []
for line in open('graphs_gt2.txt'):
    p = line.split(); n = int(p[0]); E = [tuple(map(int, x.split('-'))) for x in p[1:]]
    c = ns2.ns_cert(n, E, 3)
    ok, k, neq, rk = ns2.ns_rows(n, E, 3)
    assert ok == (c is not None)
    s = 'n=%d m=%d degree 3: %d unknowns, %d equations, rank %d, certificate %s' % (n, len(E), k, neq, rk, 'yes' if c else 'no')
    if c: s += ' (verified sums to 1: %s)' % ns2.verify(n, E, c)
    print(s, flush=True); out.append(line.strip()); out.append('  ' + s)
    if c: out += ['    ' + l for l in ns2.fmt_cert(c)]
open('deg3.txt', 'w').write('\n'.join(out) + '\n')
