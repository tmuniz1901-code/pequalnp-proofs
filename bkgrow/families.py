"""Families (read from tasks b6768d35f6b7 / ed4e1f2b986e): Hajos joins of min-degree-3 base graphs (degree cap 4 kept by joining at degree-3 vertices).
Join(G1,x1y1; G2,x2y2): delete x1y1 and x2y2, identify x1=x2, add edge y1y2. Need deg(x1)=deg(x2)=3 so merged vertex has degree 4; y keeps degree.
Chains: repeated joins. Standard library only."""
import sys, time
from bkcmp import *
from nsosym import colourable
D = 'C:/Users/t198/pnp/scratch-main/og/drafts/ns2b/lv/'
def degs(n, E):
    d = [0]*n
    for a, b in E: d[a] += 1; d[b] += 1
    return d
def join(G1, G2):
    (n1, E1), (n2, E2) = G1, G2
    d1, d2 = degs(n1, E1), degs(n2, E2)
    x1 = next(v for v in range(n1) if d1[v] == 3)
    x2 = next(v for v in range(n2) if d2[v] == 3)
    y1 = next(u if v == x1 else v for u, v in E1 if x1 in (u, v))
    y2 = next(u if v == x2 else v for u, v in E2 if x2 in (u, v))
    E = [e for e in E1 if e != (x1, y1) and e != (y1, x1)]
    # relabel G2: x2 -> x1, others shifted
    mp = {}; k = n1
    for v in range(n2):
        if v == x2: mp[v] = x1
        else: mp[v] = k; k += 1
    for u, v in E2:
        if {u, v} == {x2, y2}: continue
        E.append((mp[u], mp[v]))
    E.append((y1, mp[y2]))
    return k, sorted(tuple(sorted(e)) for e in E)
def triangle_free(n, E):
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    return not any(adj[a] & adj[b] for a, b in E)
if __name__ == '__main__':
    base = {'G12.1': parse('C:/Users/t198/pnp/scratch-main/og/drafts/ns2/graphs.txt')[0]}
    base['G15.C1'] = parse(D + 'C15.txt')[0]
    base['G16.C1'] = parse(D + 'C16.txt')[0]
    which = sys.argv[1]; kmax = int(sys.argv[2])
    B = base[which]; G = B; out = []
    for k in range(1, kmax + 1):
        if k > 1: G = join(G, B)
        n, E = G
        assert max(degs(n, E)) <= 4 and triangle_free(n, E) and not colourable(n, E)
        L = [frozenset({0, 1, 2})] * n; adj = mk(n, E); t = time.time()
        g, h = depth_edge(adj, E, L, False, 5), depth_edge(adj, E, L, True, 5)
        s = '%s chain of %d copies: n=%d m=%d | edge-rooted f=%s f+2s=%s (%.0fs)' % (which, k, n, len(E), g, h, time.time() - t)
        a = depth(adj, L, False, 5) if n <= 34 else None; b = depth(adj, L, True, 5) if n <= 34 else None
        s += ' | adaptive f=%s f+2s=%s' % (a, b)
        print(s, flush=True); out.append(s)
        open('fam_%s.txt' % which, 'w').write('\n'.join(out) + '\n')
