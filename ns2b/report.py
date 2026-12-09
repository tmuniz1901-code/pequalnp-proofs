"""Assemble results.txt for NS2-SCAN (d0ec19479a7b) from the scan files."""
import re
scans = ['scan_le14.txt', 'scan_15.txt', 'scan_16.txt']
summ, body = [], []
for fn in scans:
    txt = open(fn).read().split('\n')
    k = txt.index('')
    summ += [l for l in txt[1:k] if l.startswith('n=')]
    body += txt[k + 1:]
passes = []
for i, l in enumerate(body):
    if 'degree-1 passes' in l:
        m = re.match(r'(\S+) n=(\d+) m=(\d+)', l)
        passes.append((int(m.group(2)), int(m.group(3)), m.group(1), l, body[i + 1].strip()))
d2pass = [p for p in passes if 'degree-2 REFUTES' in p[3]]
out = ['NS2-SCAN (d0ec19479a7b): degree-2 GF(2) Nullstellensatz test (NS2-CHECK system: x_v^3+1 per vertex,',
       'x_u^2+x_u x_v+x_v^2 per edge, multipliers of degree <= 2) on every non-3-colourable triangle-free graph',
       'of max degree <= 4 that the degree-1 test does not refute.',
       '',
       'Graph sets (exhaustive, up to isomorphism, connected; a disconnected graph is refuted iff a component is):',
       '  n <= 14: every such graph (../ns2: run.sh, cross-checked by check.sh against plain one-vertex',
       '           extension of all 2,659,329 connected triangle-free max-deg-4 graphs on 13 vertices).',
       '  n = 15:  every such graph: the 4-vertex-critical candidates C15 (min degree >= 3) plus all',
       '           one-vertex extensions of the 31 graphs at n = 14 (run2.sh).',
       '  n = 16:  every such graph the same way (run3.sh): C16 from all 26,725,506 graphs of Q14 by the',
       '           two-level search, plus all one-vertex extensions of the 110 graphs at n = 15.',
       '  Graphs with no 4-critical part below n come only from the min-degree->=3 search, so 4-critical',
       '  graphs (min degree >= 3) are covered in full; the non-critical ones are covered by the extensions.',
       '',
       'per n: graphs | vertex-critical | edge-critical (4-critical) | degree-1 passes = tried at degree 2',
       '[of them 4-critical] | degree-2 refuted | degree-2 not refuted']
out += summ
tot = [0, 0, 0]
for l in summ:
    f = l.split('|')
    tot[0] += int(f[3].split('[')[0]); tot[1] += int(f[4]); tot[2] += int(f[5])
out.append('total tried %d, refuted at degree 2: %d, not refuted: %d' % tuple(tot))
out.append('')
if d2pass:
    d2pass.sort()
    n, m, name, l, e = d2pass[0]
    out.append('Smallest degree-2 pass (refuted at degree 2, not at degree 1): %s n=%d m=%d' % (name, n, m))
    out.append('  ' + e)
else:
    out.append('Smallest degree-2 pass (refuted at degree 2, not at degree 1): none up to 16 vertices.')
out.append('')
out.append('Every graph that degree 1 does not refute (edge lists), with its degree-2 result:')
for n, m, name, l, e in sorted(passes):
    out.append(l)
    out.append('    ' + e)
open('results.txt', 'w').write('\n'.join(out) + '\n')
print('\n'.join(out[:40]))
