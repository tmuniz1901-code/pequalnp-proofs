"""R2 scan: for every graph and EVERY starting edge (colours (0,1) fixed), least number k of free vertex branches (with forcing) that refutes all branches;
per graph the max over edges. Standard library only. Usage: python r2scan.py   (uses multiprocessing)"""
import sys, collections
from multiprocessing import Pool
sys.path.insert(0, '../bkcmp')
from bkcmp import parse
D = 'C:/Users/t198/pnp/scratch-main/og/drafts/ns2b/lv/'
def forcing(adj, dom):
    dom = list(dom); st = [v for v in range(len(dom)) if len(dom[v]) == 1]
    while st:
        v = st.pop()
        if len(dom[v]) != 1: continue
        (c,) = dom[v]
        for u in adj[v]:
            if c in dom[u]:
                dom[u] = dom[u] - {c}
                if not dom[u]: return None
                if len(dom[u]) == 1: st.append(u)
    return tuple(dom)
def refutes(adj, dom, k):
    d = forcing(adj, dom)
    if d is None: return True
    if k == 0: return False
    return any(all(refutes(adj, d[:v] + (frozenset([c]),) + d[v+1:], k-1) for c in d[v]) for v in range(len(d)) if len(d[v]) > 1)
def work(args):
    name, n, E = args
    adj = [set() for _ in range(n)]
    for a, b in E: adj[a].add(b); adj[b].add(a)
    worst = 0; bad = []
    for e in E:
        d = [frozenset({0, 1, 2})]*n; d[e[0]] = frozenset({0}); d[e[1]] = frozenset({1}); d = tuple(d)
        k = 0
        while k <= 2 and not refutes(adj, d, k): k += 1
        if k > 2: bad.append(e)       # needs >= 3 vertex branches after the edge fix
        worst = max(worst, k)
    return name, n, len(E), worst, bad
if __name__ == '__main__':
    jobs = []
    for n, E in parse('C:/Users/t198/pnp/scratch-main/og/drafts/ns2/graphs.txt'): jobs.append(('N%d' % n, n, [tuple(e) for e in E]))
    for tag in ('T15', 'T16'):
        for n, E in parse(D + tag + '.txt'): jobs.append((tag, n, [tuple(e) for e in E]))
    jobs = [(('%s.%d' % (j[0], i)), j[1], j[2]) for i, j in enumerate(jobs)]
    out = []; hist = collections.defaultdict(collections.Counter); fails = []
    with Pool(11) as p:
        for name, n, m, worst, bad in p.imap_unordered(work, jobs, chunksize=2):
            hist[n][worst if worst <= 2 else '>=3'] += 1
            if bad: fails.append((name, n, m, bad))
    for n in sorted(hist): print('n=%d: max over edges of least vertex branches after edge fix -> %s' % (n, dict(hist[n])))
    print('graphs failing R2 (some edge needs >= 3 vertex branches): %d' % len(fails))
    for f in fails: print(f)
    open('r2scan.txt', 'w').write('\n'.join('n=%d: %s' % (n, dict(hist[n])) for n in sorted(hist)) + '\nfailing: %r\n' % (fails,))
