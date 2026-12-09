"""NS2-SCAN: degree-d Nullstellensatz test over GF(2) for 3-colouring (d = 1, 2).

Encoding (De Loera, Lee, Margulies, Onn 2009), as in NS1-CHECK: in GF(2)[x_0..x_{n-1}]
  vertex polynomials  f_v  = x_v^3 + 1                      (v a vertex)
  edge polynomials    g_uv = x_u^2 + x_u x_v + x_v^2        (uv an edge)
A degree-d certificate is a family of multipliers b_v, b_uv of degree <= d with
  sum_v b_v f_v + sum_uv b_uv g_uv = 1   in GF(2)[x]   (no reduction, plain polynomial ring).
One exists iff 1 lies in the GF(2)-span of { m * P : P a generator, m a monomial of degree <= d },
which is one sparse linear system over GF(2), solved here by elimination on bitsets.
A certificate proves the graph is not 3-colourable (sound at every degree).
Degree 0 never works (the x_v^3 terms cannot cancel), so the least degree is 1, 2 or >2.

Usage:
  python ns2.py demo                      C13(1,5), Chvatal, and controls C5 / Petersen
  python ns2.py file <graphs.txt> <out>   each input line: n u-v u-v ...; writes results + certificates
Standard library only.
"""
import sys, itertools, json, time

def monos_upto(n, d):
    out = [()]
    for k in range(1, d + 1):
        out += list(itertools.combinations_with_replacement(range(n), k))
    return out

def generators(n, E):
    G = []
    for v in range(n):
        G.append((('f', v), [(v, v, v), ()]))
    for (u, v) in E:
        G.append((('g', u, v), [(u, u), (u, v), (v, v)]))
    return G

def mul(a, b):
    return tuple(sorted(a + b))

def ns_cert(n, E, d):
    """Return a certificate {generator label: [monomials of its multiplier]} or None."""
    G = generators(n, E)
    M = monos_upto(n, d)
    idx = {(): 0}
    cols = []
    for gi, (lab, terms) in enumerate(G):
        for m in M:
            bits = 0
            for t in terms:
                p = mul(m, t)
                j = idx.get(p)
                if j is None:
                    j = len(idx); idx[p] = j
                bits ^= 1 << j
            cols.append((gi, m, bits))
    # reorder bit positions: higher degree -> higher bit, so constant stays the lowest pivot
    order = sorted(idx, key=lambda p: (len(p), p))
    remap = {idx[p]: k for k, p in enumerate(order)}
    def rb(bits):
        out = 0
        while bits:
            low = bits & -bits; j = low.bit_length() - 1; bits ^= low
            out |= 1 << remap[j]
        return out
    basis = {}
    for ci, (gi, m, bits) in enumerate(cols):
        v = rb(bits); comb = 1 << ci
        while v:
            p = v.bit_length() - 1
            b = basis.get(p)
            if b is None:
                basis[p] = (v, comb); break
            v ^= b[0]; comb ^= b[1]
    t = 1; comb = 0
    while t:
        p = t.bit_length() - 1
        b = basis.get(p)
        if b is None: return None
        t ^= b[0]; comb ^= b[1]
    cert = {}
    for ci in range(len(cols)):
        if comb >> ci & 1:
            gi, m, _ = cols[ci]
            cert.setdefault(G[gi][0], []).append(m)
    return cert

def verify(n, E, cert):
    """Independent check: multiply out sum of multiplier * generator over GF(2); must equal 1."""
    gens = {lab: terms for lab, terms in generators(n, E)}
    acc = {}
    for lab, ms in cert.items():
        if lab not in gens: return False
        for m in ms:
            for t in gens[lab]:
                e = [0] * n
                for x in m + t: e[x] += 1
                key = tuple(e)
                acc[key] = acc.get(key, 0) ^ 1
    live = [k for k, c in acc.items() if c]
    return live == [tuple([0] * n)]

def ns_rows(n, E, d):
    """Second, independent decision of the same question: rows = monomials (equations), columns =
    unknown coefficients, plus the right side; Gaussian elimination on [A|b] over GF(2).
    Returns (solvable, #unknowns, #equations, rank)."""
    G = generators(n, E)
    M = monos_upto(n, d)
    rows = {}
    k = 0
    for lab, terms in G:
        for m in M:
            for t in terms:
                e = [0] * n
                for x in m + t: e[x] += 1
                key = tuple(e)
                rows[key] = rows.get(key, 0) ^ (1 << (k + 1))
            k += 1
    zero = tuple([0] * n)
    rows[zero] = rows.get(zero, 0) ^ 1          # bit 0 = right-hand side
    piv = {}
    solvable = True
    for r in rows.values():
        while r >> 1:
            p = r.bit_length() - 1
            if p in piv: r ^= piv[p]
            else: piv[p] = r; break
        else:
            if r & 1: solvable = False
    return solvable, k, len(rows), len(piv)

STATS = []

def least_degree(n, E, dmax=2):
    for d in range(1, dmax + 1):
        c = ns_cert(n, E, d)
        ok, k, neq, rk = ns_rows(n, E, d)
        STATS.append('  degree %d: %d unknowns, %d monomial equations, rank %d, solvable %s' % (d, k, neq, rk, ok))
        assert ok == (c is not None), 'the two eliminations disagree'
        if c is not None:
            assert verify(n, E, c), 'certificate failed to verify'
            return d, c
    return None, None

def fmt_mono(m):
    if not m: return '1'
    out = []
    for v in sorted(set(m)):
        k = m.count(v)
        out.append('x%d' % v + ('^%d' % k if k > 1 else ''))
    return '*'.join(out)

def fmt_cert(cert):
    lines = []
    def labkey(l): return (0 if l[0] == 'f' else 1,) + tuple(l[1:])
    for lab in sorted(cert, key=labkey):
        ms = sorted(cert[lab], key=lambda m: (-len(m), m))
        name = 'f%d' % lab[1] if lab[0] == 'f' else 'g%d_%d' % (lab[1], lab[2])
        lines.append('%s * (%s)' % (name, ' + '.join(fmt_mono(m) for m in ms)))
    return lines

def col3(n, E):
    adj = [0] * n
    for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
    col = [-1] * n
    order = list(range(n))
    def bt(i):
        if i == n: return True
        v = order[i]
        for c in range(3):
            if all(col[w] != c for w in range(n) if adj[v] >> w & 1):
                col[v] = c
                if bt(i + 1): return True
                col[v] = -1
        return False
    return bt(0)

def triangle_free(n, E):
    adj = [0] * n
    for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
    return all(not (adj[u] & adj[v]) for u, v in E)

def c13_15():
    return 13, sorted({tuple(sorted((i, (i + s) % 13))) for i in range(13) for s in (1, 5)})

def chvatal():
    L = {0: [1, 4, 6, 9], 1: [2, 5, 7], 2: [3, 6, 8], 3: [4, 7, 9], 4: [5, 8], 5: [10, 11],
         6: [10, 11], 7: [8, 11], 8: [10], 9: [10, 11]}
    return 12, sorted((u, v) for u in L for v in L[u])

def c5():
    return 5, [(i, (i + 1) % 5) if i < 4 else (0, 4) for i in range(5)]

def petersen():
    E = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return 10, sorted(tuple(sorted(e)) for e in E)

def k4():
    return 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def w5():
    return 6, [(i, (i + 1) % 5) if i < 4 else (0, 4) for i in range(5)] + [(i, 5) for i in range(5)]

def groetzsch():
    E = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, (i + 1) % 5) for i in range(5)] +         [(5 + i, (i - 1) % 5) for i in range(5)] + [(5 + i, 10) for i in range(5)]
    return 11, sorted(tuple(sorted(e)) for e in E)

def report(name, n, E, out):
    t0 = time.time()
    del STATS[:]
    d, c = least_degree(n, E)
    dt = time.time() - t0
    head = '%s n=%d m=%d triangle_free=%s 3col=%s maxdeg=%d least_NS_degree=%s (%.1fs)' % (
        name, n, len(E), triangle_free(n, E), col3(n, E),
        max(sum(1 for e in E if v in e) for v in range(n)), d if d else '>2', dt)
    print(head, flush=True)
    out.append(head)
    out += STATS
    if c:
        nm = sum(len(ms) for ms in c.values())
        out.append('  certificate: %d generators, %d multiplier terms; multiplied out over GF(2) it sums to 1: %s' % (len(c), nm, verify(n, E, c)))
        out += ['  ' + l for l in fmt_cert(c)]
    return d, c

if __name__ == '__main__':
    if sys.argv[1] == 'demo':
        out = []
        for name, (n, E) in [('C13(1,5)', c13_15()), ('Chvatal', chvatal()), ('C5', c5()), ('Petersen', petersen()),
                           ('K4', k4()), ('W5', w5()), ('Groetzsch', groetzsch())]:
            report(name, n, E, out)
        open(sys.argv[2] if len(sys.argv) > 2 else 'demo.txt', 'w').write('\n'.join(out) + '\n')
    elif sys.argv[1] == 'file':
        out = []
        for line in open(sys.argv[2]):
            parts = line.split()
            if not parts: continue
            n = int(parts[0]); E = [tuple(map(int, p.split('-'))) for p in parts[1:]]
            report('graph ' + ' '.join(parts), n, E, out)
        open(sys.argv[3], 'w').write('\n'.join(out) + '\n')
