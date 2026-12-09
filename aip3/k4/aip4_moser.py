"""eng: level-4 all-subsets affine integer system (AIP^4) for 3-colouring the Moser spindle, and an F_2
infeasibility certificate. Standard library only.
System: integer variables x[S][f] for every vertex set S with |S| <= 4 and every proper map f: S -> {0,1,2}
(no consistency pruning). Equations:
  (N)  x[{}] = 1
  (E)  for |S| <= 3, v not in S, g proper on S:  sum_{c: g+(v->c) proper} x[S+v][g+(v->c)] = x[S][g]
Usage: python aip4_moser.py find   -> writes cert.json (the equations whose sum is 0 = 1 mod 2)
       python aip4_moser.py check  -> rebuilds the system and checks the certificate mod 2"""
import itertools, json, sys
N = 7
EDGES = sorted([(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5),(4,6),(5,6),(3,6)])
K = 4
def build(n, E, k):
    Es = set(E)
    def proper(S, f):
        return all(not ((S[i], S[j]) in Es and f[i] == f[j]) for i in range(len(S)) for j in range(i + 1, len(S)))
    H = {S: [f for f in itertools.product(range(3), repeat=r) if proper(S, f)]
         for r in range(k + 1) for S in itertools.combinations(range(n), r)}
    var = {}
    for S in H:
        for f in H[S]: var[(S, f)] = len(var)
    eqs = [('N',)]; rows = [({var[((), ())]: 1}, 1)]
    for S in H:
        if len(S) >= k: continue
        for v in range(n):
            if v in S: continue
            T = tuple(sorted(S + (v,))); pos = [T.index(u) for u in S]
            for g in H[S]:
                r = {var[(S, g)]: -1}
                for f in H[T]:
                    if tuple(f[p] for p in pos) == g: r[var[(T, f)]] = r.get(var[(T, f)], 0) + 1
                eqs.append(('E', list(S), list(g), v)); rows.append((r, 0))
    return H, var, eqs, rows
def mod2_cert(rows):
    piv = {}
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
        elif b: return [t for t in range(len(rows)) if comb >> t & 1]
    return None
def check(rows, ys):
    acc = {}
    for i in ys:
        for j, c in rows[i][0].items(): acc[j] = (acc.get(j, 0) + c) % 2
    return all(v == 0 for v in acc.values()), sum(rows[i][1] for i in ys) % 2
if __name__ == '__main__':
    H, var, eqs, rows = build(N, EDGES, K)
    print('variables', len(var), {r: sum(len(H[S]) for S in H if len(S) == r) for r in range(K + 1)}, 'equations', len(rows))
    if sys.argv[1:] == ['find']:
        ys = mod2_cert(rows)
        print('certificate equations', len(ys), 'check', check(rows, ys))
        json.dump({'graph_edges': EDGES, 'k': K, 'certificate_equations': [eqs[i] for i in ys]}, open('cert.json', 'w'), indent=0)
    else:
        c = json.load(open('cert.json'))
        assert [tuple(e) for e in c['graph_edges']] == EDGES and c['k'] == K
        idx = {json.dumps(list(e)): i for i, e in enumerate(eqs)}
        ys = [idx[json.dumps(list(e))] for e in c['certificate_equations']]
        ok, rhs = check(rows, ys)
        print('equations in certificate', len(ys), 'y^T A == 0 mod 2:', ok, 'y^T b mod 2:', rhs,
              '=> no integer solution' if ok and rhs == 1 else '=> NOT a certificate')
