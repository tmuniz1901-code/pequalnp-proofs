# Minimal resolution width of the 3-COL CNF via the Atserias-Dalmau game (greatest fixpoint).
import itertools, sys
def cnf(n, edges):
    var = lambda v, c: 3*v + c
    cl = [[(var(v,c), True) for c in range(3)] for v in range(n)]
    for (u,v) in edges:
        for c in range(3): cl.append([(var(u,c), False), (var(v,c), False)])
    return 3*n, cl
def duplicator_wins(nv, cl, k):
    # partial assignment = tuple of (var,val) sorted by var
    byvar = {}
    for ci, c in enumerate(cl):
        for (x, s) in c: byvar.setdefault(x, []).append(ci)
    def consistent(a):
        d = dict(a)
        for (x, _) in a:
            for ci in byvar.get(x, ()):
                if all((l[0] in d) and (d[l[0]] != l[1]) for l in cl[ci]): return False
        return True
    H = set([()])
    layer = [()]
    for size in range(k):
        nxt = []
        for a in layer:
            last = a[-1][0] if a else -1
            for x in range(last+1, nv):
                for val in (False, True):
                    b = a + ((x, val),)
                    if consistent(b): nxt.append(b)
        H.update(nxt); layer = nxt
    changed = True
    while changed:
        changed = False
        rem = []
        for a in H:
            ok = True
            if len(a) < k:
                dom = {x for x, _ in a}
                for x in range(nv):
                    if x in dom: continue
                    e0 = tuple(sorted(a + ((x, False),)))
                    e1 = tuple(sorted(a + ((x, True),)))
                    if e0 not in H and e1 not in H: ok = False; break
            if ok and a:
                for i in range(len(a)):
                    if a[:i] + a[i+1:] not in H: ok = False; break
            if not ok: rem.append(a)
        if rem:
            changed = True
            for a in rem: H.discard(a)
    return () in H
def minwidth(n, edges, kmax):
    nv, cl = cnf(n, edges)
    for k in range(3, kmax+1):
        if not duplicator_wins(nv, cl, k): return k   # Spoiler wins: width <= k
    return None
G = {
 'K4': (4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]),
 'W5': (6, [(0,1),(1,2),(2,3),(3,4),(4,0)] + [(5,i) for i in range(5)]),
 'Moser': (7, [(0,1),(0,2),(1,2),(1,3),(2,3),(4,5),(4,6),(5,6),(0,4),(0,5)] + [(3,6)]),
}
if __name__ == '__main__':
    for name in sys.argv[1:]:
        n, e = G[name]; print(name, 'n=%d' % n, 'min width', minwidth(n, e, 5), flush=True)
