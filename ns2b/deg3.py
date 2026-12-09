"""Bonus: degree-3 test (same system, multipliers of degree <= 3) on the edge-critical graphs that
degree 2 does not refute. usage: python deg3.py <out> <scan file> ..."""
import sys, time
import ns2
out = []
for fn in sys.argv[2:]:
    lines = open(fn).read().split('\n')
    for i, l in enumerate(lines):
        if ' edge-critical' in l and 'degree-2 does not refute' in l:
            p = lines[i + 1].split()[1:]
            E = [tuple(map(int, x.split('-'))) for x in p]
            n = int(l.split(' n=')[1].split()[0])
            t0 = time.time()
            c = ns2.ns_cert(n, E, 3)
            ok, k, neq, rk = ns2.ns_rows(n, E, 3)
            assert ok == (c is not None)
            s = '%s degree 3: %d unknowns, %d equations, rank %d, %s (%.0fs)' % (
                l.split()[0] + ' n=%d m=%d' % (n, len(E)), k, neq, rk,
                ('REFUTES, verified sum = 1: %s' % ns2.verify(n, E, c)) if c else 'does not refute', time.time() - t0)
            print(s, flush=True); out.append(s)
            open(sys.argv[1], 'w').write('\n'.join(out) + '\n')
