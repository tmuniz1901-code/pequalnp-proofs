"""eng: level-3 all-triples affine integer system (AIP^3) for 3-colouring the Groetzsch graph, and an
F_2 infeasibility certificate. Standalone (no imports beyond the standard library).
System: integer variables x[S][f] for every vertex set S with |S| <= 3 and every proper map f: S -> {0,1,2}
(a = |S|=1, b = |S|=2, t = |S|=3). Equations:
  (N)  x[{}] = 1                                  (the empty map)
  (E)  for |S| <= 2, v not in S, g proper on S:  sum_{c: g+(v->c) proper} x[S+v][g+(v->c)] = x[S][g]
       S={}: sum_c a(v,c) = 1;  S={u}: sum_c b(uv, g(u), c) = a(u, g(u));  S={u,w}: sum_c t(uwv, .., c) = b(uw, ..)
Usage: python aip3_groetzsch.py find   -> writes cert.json (equations with coefficient 1 mod 2)
       python aip3_groetzsch.py check  -> rebuilds the system and checks the certificate mod 2"""
import itertools, json, sys

def groetzsch():
    C5 = [(i, (i + 1) % 5) for i in range(5)]
    E = list(C5) + [(u, 5 + v) for u, v in C5] + [(v, 5 + u) for u, v in C5] + [(5 + i, 10) for i in range(5)]
    return 11, sorted(tuple(sorted(e)) for e in E)

def build(n, E, triples=None):
    Es = set(E)
    def proper(S, f):
        return all(not ((S[i], S[j]) in Es and f[i] == f[j]) for i in range(len(S)) for j in range(i + 1, len(S)))
    H = {}
    for r in range(4):
        for S in itertools.combinations(range(n), r):
            if r == 3 and triples is not None and S not in triples: continue
            H[S] = [f for f in itertools.product(range(3), repeat=r) if proper(S, f)]
    var = {}
    for S in H:
        for f in H[S]: var[(S, f)] = len(var)
    eqs = [('N',)]          # descriptors
    rows = [({var[((), ())]: 1}, 1)]
    for S in H:
        if len(S) >= 3: continue
        for v in range(n):
            if v in S: continue
            T = tuple(sorted(S + (v,)))
            if T not in H: continue
            pos = [T.index(u) for u in S]
            for g in H[S]:
                r = {var[(S, g)]: -1}
                for f in H[T]:
                    if tuple(f[p] for p in pos) == g: r[var[(T, f)]] = r.get(var[(T, f)], 0) + 1
                eqs.append(('E', list(S), list(g), v)); rows.append((r, 0))
    return H, var, eqs, rows

def mod2_cert(rows):
    """row reduction over F_2 of [A|b] with tracked combinations; returns row indices of y or None"""
    piv = {}  # pivot col -> (bits, rhs, comb)
    for i, (r, rhs) in enumerate(rows):
        bits = 0
        for j, c in r.items():
            if c % 2: bits ^= 1 << j
        b = rhs % 2; comb = 1 << i
        while bits:
            p = bits.bit_length() - 1
            if p not in piv: break
            pb, pr, pc = piv[p]; bits ^= pb; b ^= pr; comb ^= pc
        if bits: piv[bits.bit_length() - 1] = (bits, b, comb)
        elif b: return [k for k in range(len(rows)) if comb >> k & 1]
    return None

def check(rows, ys):
    acc = {}
    for i in ys:
        for j, c in rows[i][0].items(): acc[j] = (acc.get(j, 0) + c) % 2
    return all(v == 0 for v in acc.values()), sum(rows[i][1] for i in ys) % 2

if __name__ == '__main__':
    n, E = groetzsch()
    H, var, eqs, rows = build(n, E)
    cnt = {r: sum(len(H[S]) for S in H if len(S) == r) for r in range(4)}
    # brute-force count of all proper partial maps, to confirm nothing is pruned
    Es = set(E)
    allp = {r: sum(1 for S in itertools.combinations(range(n), r) for f in itertools.product(range(3), repeat=r)
                   if all(not ((S[i], S[j]) in Es and f[i] == f[j]) for i in range(r) for j in range(i + 1, r))) for r in range(4)}
    print('vertices', n, 'edges', len(E), 'variables', len(var), 'by size', cnt, 'all proper partial maps', allp, 'equations', len(rows))
    if sys.argv[1:] == ['find']:
        ys = mod2_cert(rows)
        print('certificate rows', len(ys), 'check (A^T y = 0 mod 2, b^T y mod 2):', check(rows, ys))
        json.dump({'graph_edges': E, 'certificate_equations': [eqs[i] for i in ys]}, open('cert.json', 'w'), indent=0)
    else:
        c = json.load(open('cert.json'))
        idx = {json.dumps(list(e)): i for i, e in enumerate(eqs)}
        ys = [idx[json.dumps(list(e))] for e in c['certificate_equations']]
        assert [tuple(e) for e in c['graph_edges']] == E
        ok, rhs = check(rows, ys)
        print('equations in certificate', len(ys), 'y^T A == 0 mod 2:', ok, 'y^T b mod 2:', rhs, '=> no integer solution' if ok and rhs == 1 else '=> NOT a certificate')
