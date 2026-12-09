exec(open('par.py').read())
from sim import *
def mk(n,edges):
    m=0
    for u,v in edges: m|=1<<pairIdx(u,v)
    return m
def fam(name,base,nb,charge):
    # base graph on vertices 1..nb ; apex 0 adjacent to charged set
    edges=[(a+1,b+1) for a,b in base]+[(0,c+1) for c in charge]
    n=nb+1; m=mk(n,edges); return name,n,m
K4=[(a,b) for a in range(4) for b in range(a+1,4)]
K33=[(a,b) for a in range(3) for b in range(3,6)]
P=[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]
P=[(min(a,b),max(a,b)) for a,b in P]
for nm,base,nb,ch in [('K4',K4,4,[0]),('K4',K4,4,[0,1]),('K33',K33,6,[0]),('K33',K33,6,[0,2,4]),('K33',K33,6,[0,1]),('Petersen',P,10,[0]),('Petersen',P,10,[3,4]),('Petersen',P,10,[0,1,2,3,4])]:
    name,n,m=fam(nm,base,nb,ch); print(name,'charge',ch,'n=',n,'answer',answer(n,3,m,rules),'expected',len(ch)%2==0,flush=True)
