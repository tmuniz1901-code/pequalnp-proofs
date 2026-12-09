# order-free lists (r=2, length<=3): which are correct on every graph with <=5 vertices, and do they stay correct on W5 (n=6), Moser (n=7)?
import itertools, sys, time
from sim import answer, wf, threeCol
from width import G, minwidth
def mask_of(n, edges):
    m = 0
    for (u,v) in edges:
        lo,hi = min(u,v),max(u,v); m |= 1 << (hi*(hi-1)//2+lo)
    return m
def rules_opts(j, d, r):
    o = []
    for a in range(1,r+1):
        for b in range(1,r+1):
            o.append(('E',a,b)); o.append(('eq',a,b))
    for i in range(1,j+1):
        o.append(('not',i))
        for k in range(i,j+1): o.append(('and',i,k)); o.append(('or',i,k))
        for a in range(1,r+1): o.append(('ex',a,i))
    for i in range(1,d+1): o.append(('prev',i))
    return o
def lists(r, d):
    def rec(j, acc):
        if j == d: yield list(acc); return
        for o in rules_opts(j, d, r):
            acc.append(o); yield from rec(j+1, acc); acc.pop()
    yield from rec(0, [])
r = int(sys.argv[1]); d = int(sys.argv[2]); tlimit = float(sys.argv[3])
t0 = time.time()
allg = {n: list(range(2**(n*(n-1)//2))) for n in range(1,6)}
tc = {(n,m): threeCol(n,m) for n in range(1,6) for m in allg[n]}
tot = surv5 = 0; surv_big = []
for L in lists(r, d):
    if time.time() - t0 > tlimit: print('timeout'); break
    if not wf(r, False, L): continue
    tot += 1; ok = True
    for n in (2,3,4,5):
        for m in allg[n]:
            if answer(n,r,m,L) != tc[(n,m)]: ok = False; break
        if not ok: break
    if not ok: continue
    surv5 += 1
    res = []
    for name in ('W5','Moser'):
        n, e = G[name]; res.append(answer(n, r, mask_of(n,e), L))
    surv_big.append((L, res)); print('SURVIVOR', L, 'W5,Moser answers (yes=True):', res, flush=True)
print('lists', tot, 'correct on n<=5:', surv5, 'elapsed', round(time.time()-t0))
