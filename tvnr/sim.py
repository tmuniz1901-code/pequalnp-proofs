# exact Python mirror of PEqualNP/Defs/UniformTemplate.lean (Rule, evalRule, round, iter, answer, wfAux, threeCol)
import itertools, re, sys
def dig(n,t,a): return (t//n**(a-1))%n
def pairIdx(u,v):
    lo,hi=min(u,v),max(u,v); return hi*(hi-1)//2+lo
def adj(m,u,v): return u!=v and (m>>pairIdx(u,v))&1==1
def maskOf(N,p):
    acc=0
    for t in range(N):
        if p(t): acc|=1<<t
    return acc
def getRel(l,i): return l[i-1] if 1<=i<=len(l) else 0
class Ctx:
    def __init__(s,n,r,m):
        s.n,s.r,s.m=n,r,m; s.N=n**r; s.full=2**s.N-1; s.cache={}
    def ev(s,prv,cur,rl):
        n,r,m,N=s.n,s.r,s.m,s.N; k=rl[0]
        if k=='E': a,b=rl[1:]; return maskOf(N,lambda t:adj(m,dig(n,t,a),dig(n,t,b)))
        if k=='eq': a,b=rl[1:]; return maskOf(N,lambda t:dig(n,t,a)==dig(n,t,b))
        if k=='lt': a,b=rl[1:]; return maskOf(N,lambda t:dig(n,t,a)<dig(n,t,b))
        if k=='and': return getRel(cur,rl[1])&getRel(cur,rl[2])
        if k=='or': return getRel(cur,rl[1])|getRel(cur,rl[2])
        if k=='not': return s.full^getRel(cur,rl[1])
        if k=='ex':
            a,i=rl[1:]; w=getRel(cur,i); p=n**(a-1)
            return maskOf(N,lambda t:any((w>>(t-dig(n,t,a)*p+v*p))&1 for v in range(n)))
        if k=='prev': return getRel(prv,rl[1])
def answer(n,r,m,rules):
    c=Ctx(n,r,m)
    # static rules (E/eq/lt) do not depend on state: cache them
    stat={i:c.ev([],[],rl) for i,rl in enumerate(rules) if rl[0] in('E','eq','lt')}
    def rnd(prv):
        cur=[]
        for i,rl in enumerate(rules):
            cur.append(stat[i] if i in stat else c.ev(prv,cur,rl))
        return cur
    R=len(rules)*n**r
    s=[0]*len(rules); seen={tuple(s):0}; hist=[tuple(s)]
    for k in range(1,R+1):
        s=rnd(s); t=tuple(s)
        if t in seen:  # cycle: state_k == state_j
            j=seen[t]; per=k-j; idx=j+(R-j)%per; s=list(hist[idx]); break
        seen[t]=k; hist.append(t)
    return getRel(s,len(rules))==c.full
def wf(r,ordered,rules):
    d=len(rules)
    if d==0: return False
    for j,rl in enumerate(rules):
        v=lambda a:1<=a<=r; e=lambda i:1<=i<=j
        k=rl[0]
        ok={'E':lambda:v(rl[1]) and v(rl[2]),'eq':lambda:v(rl[1]) and v(rl[2]),
            'lt':lambda:ordered and v(rl[1]) and v(rl[2]),'and':lambda:e(rl[1]) and e(rl[2]),
            'or':lambda:e(rl[1]) and e(rl[2]),'not':lambda:e(rl[1]),'ex':lambda:v(rl[1]) and e(rl[2]),
            'prev':lambda:1<=rl[1]<=d}[k]()
        if not ok: return False
    return True
def threeCol(n,m):
    return any(all(not(adj(m,u,v) and (c//3**u)%3==(c//3**v)%3) for u in range(n) for v in range(n)) for c in range(3**n))
def parse(path):
    txt=open(path).read(); body=txt[txt.index('[',txt.index('def')):txt.index(']')]
    out=[]
    for mt in re.finditer(r'\.(\w+)((?: \d+)+)',body): out.append((mt.group(1),)+tuple(map(int,mt.group(2).split())))
    return out
def graphs(n):
    for m in range(2**(n*(n-1)//2)): yield m
