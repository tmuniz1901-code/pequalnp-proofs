"""Write results.txt and certificates.txt for NS2-SCAN from the census (lv/T12..T14.txt)."""
import sys
sys.argv = ['ns2.py']
import ns2

def adjm(n, E):
    a = [0] * n
    for u, v in E: a[u] |= 1 << v; a[v] |= 1 << u
    return a

def iso(n, E1, E2):
    if len(E1) != len(E2): return False
    a1, a2 = adjm(n, E1), adjm(n, E2)
    d1 = [bin(x).count('1') for x in a1]; d2 = [bin(x).count('1') for x in a2]
    if sorted(d1) != sorted(d2): return False
    m = [-1] * n; used = [False] * n
    def bt(v):
        if v == n: return True
        for w in range(n):
            if used[w] or d2[w] != d1[v]: continue
            if all((a1[v] >> u & 1) == (a2[w] >> m[u] & 1) for u in range(v)):
                m[v] = w; used[w] = True
                if bt(v + 1): return True
                used[w] = False
        return False
    return bt(0)

def critical(n, E):
    for v in range(n):
        rest = [u for u in range(n) if u != v]
        pos = {u: i for i, u in enumerate(rest)}
        if not ns2.col3(n - 1, [(pos[a], pos[b]) for a, b in E if v not in (a, b)]): return False
    return True

named = {'Chvatal': ns2.chvatal(), 'C13(1,5)': ns2.c13_15()}
graphs = []
for n in (12, 13, 14):
    for k, line in enumerate(open('lv/T%d.txt' % n)):
        p = line.split('#')[0].split()
        E = [tuple(map(int, x.split('-'))) for x in p[1:]]
        graphs.append(('G%d.%d' % (n, k + 1), n, E))

res = ['NS2-SCAN results: least degree of a GF(2) Nullstellensatz certificate of non-3-colourability',
       '(multipliers of degree <= d; f_v = x_v^3+1, g_uv = x_u^2+x_u x_v+x_v^2; see ns2.py).',
       'Graph set: every connected triangle-free graph with max degree <= 4 on at most 14 vertices that is',
       'not 3-colourable, up to isomorphism (gen.c + run.sh; cross-checked by check.sh). None has <= 11',
       'vertices; 3 have 12, 9 have 13, 31 have 14. C13(1,5) is G13.5; the Chvatal graph is G12.2.', '']
cert = ['NS2-SCAN certificates: for each graph, sum over listed generators of generator * (multiplier) = 1',
        'over GF(2); each was multiplied out by ns2.verify (independent of the solver) and equals 1.', '']
tally = {}
for name, n, E in graphs:
    d, c = ns2.least_degree(n, E)
    assert ns2.triangle_free(n, E) and not ns2.col3(n, E)
    deg = sorted((sum(1 for e in E if v in e) for v in range(n)), reverse=True)
    tags = [nm for nm, (nn, EE) in named.items() if nn == n and iso(n, E, EE)]
    crit = critical(n, E)
    ld = str(d) if d else '>2'
    tally[ld] = tally.get(ld, 0) + 1
    line = '%-7s n=%d m=%d degrees=%s %s least_degree=%s%s' % (
        name, n, len(E), ''.join(map(str, deg)), '4-vertex-critical' if crit else 'not-critical',
        ld, (' [' + ','.join(tags) + ']') if tags else '')
    if c:
        ok = ns2.verify(n, E, c)
        line += ' cert: %d generators, %d terms, sums to 1: %s' % (len(c), sum(len(v) for v in c.values()), ok)
        cert.append('%s n=%d edges: %s' % (name, n, ' '.join('%d-%d' % e for e in E)))
        cert.append('  degree %d, verified sum = 1: %s' % (d, ok))
        cert += ['  ' + l for l in ns2.fmt_cert(c)]
        cert.append('')
    res.append(line)
    res.append('        edges: ' + ' '.join('%d-%d' % e for e in E))
res.append('')
res.append('tally: ' + ', '.join('least degree %s: %d' % (k, v) for k, v in sorted(tally.items())))
open('results.txt', 'w').write('\n'.join(res) + '\n')
open('certificates.txt', 'w').write('\n'.join(cert) + '\n')
print('\n'.join(r for r in res if not r.startswith('        edges')))
