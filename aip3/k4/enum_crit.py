"""eng: exhaustive enumeration of graphs up to isomorphism on n <= 8 vertices (vertex extension + exact
isomorphism dedupe), then all 4-critical graphs on 8 and 9 vertices: every 4-critical G on n vertices is
G' + v for some graph G' on n-1 vertices (G' = G - v), so extending every (n-1)-vertex graph by one vertex
with every neighbourhood finds every n-vertex 4-critical graph. Standard library only."""
import sys, time, json

def wl(n, adj):
    col = [bin(adj[v]).count('1') for v in range(n)]
    for _ in range(n):
        sig = [(col[v], tuple(sorted(col[w] for w in range(n) if adj[v] >> w & 1))) for v in range(n)]
        keys = sorted(set(sig)); new = [keys.index(s) for s in sig]
        if len(set(new)) == len(set(col)) and _ > 0:
            col = new; break
        col = new
    return col

def key(n, adj):
    col = wl(n, adj)
    tri = [sum(1 for a in range(n) for b in range(a + 1, n) if adj[v] >> a & 1 and adj[v] >> b & 1 and adj[a] >> b & 1) for v in range(n)]
    return (n, sum(bin(a).count('1') for a in adj) // 2, tuple(sorted(zip(col, tri)))), col

def iso(n, a1, c1, a2, c2):
    if sorted(c1) != sorted(c2): return False
    order = sorted(range(n), key=lambda v: (sum(1 for u in range(n) if c1[u] == c1[v]), c1[v]))
    m = [-1] * n; used = [False] * n
    def bt(i):
        if i == n: return True
        v = order[i]
        for w in range(n):
            if used[w] or c2[w] != c1[v]: continue
            ok = True
            for j in range(i):
                u = order[j]
                if (a1[v] >> u & 1) != (a2[w] >> m[u] & 1): ok = False; break
            if ok:
                m[v] = w; used[w] = True
                if bt(i + 1): return True
                used[w] = False
        m[v] = -1
        return False
    return bt(0)

class Classes:
    def __init__(self): self.b = {}; self.count = 0
    def add(self, n, adj):
        k, col = key(n, adj)
        bucket = self.b.setdefault(k, [])
        for (a2, c2) in bucket:
            if iso(n, adj, col, a2, c2): return False
        bucket.append((adj, col)); self.count += 1; return True
    def graphs(self):
        return [a for bucket in self.b.values() for (a, c) in bucket]

def extend(n, adj, N):
    new = list(adj) + [N]
    for u in range(n):
        if N >> u & 1: new[u] |= 1 << n
    return tuple(new)

def col3(n, adj):
    order = sorted(range(n), key=lambda v: -bin(adj[v]).count('1'))
    c = [-1] * n
    def bt(i):
        if i == n: return True
        v = order[i]
        for a in range(3):
            if all(c[w] != a for w in range(n) if adj[v] >> w & 1):
                c[v] = a
                if bt(i + 1): return True
        c[v] = -1
        return False
    return bt(0)

def critical4(n, adj):
    if col3(n, adj): return False
    for u in range(n):
        for w in range(u + 1, n):
            if adj[u] >> w & 1:
                a = list(adj); a[u] &= ~(1 << w); a[w] &= ~(1 << u)
                if not col3(n, a): return False
    return True

if __name__ == '__main__':
    t0 = time.time()
    levels = {1: [(0,)]}
    known = [1, 2, 4, 11, 34, 156, 1044, 12346]
    for n in range(1, 8):
        C = Classes()
        for adj in levels[n]:
            for N in range(1 << n):
                C.add(n + 1, extend(n, adj, N))
        levels[n + 1] = C.graphs()
        print('graphs on %d vertices: %d (known %d) %.0fs' % (n + 1, C.count, known[n], time.time() - t0), flush=True)
    out = {}
    for n in (8, 9):
        C = Classes(); tested = 0
        for adj in levels[n - 1]:
            for N in range(1 << (n - 1)):
                if bin(N).count('1') < 3: continue
                g = extend(n - 1, adj, N)
                if min(bin(a).count('1') for a in g) < 3: continue
                tested += 1
                if critical4(n, g): C.add(n, g)
        gs = C.graphs()
        out[n] = [[(u, w) for u in range(n) for w in range(u + 1, n) if g[u] >> w & 1] for g in gs]
        print('4-critical graphs on %d vertices: %d (tested %d candidates) %.0fs' % (n, C.count, tested, time.time() - t0), flush=True)
    json.dump(out, open('crit_8_9.json', 'w'))
