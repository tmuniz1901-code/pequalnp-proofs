import sys, ast, re
sys.path.insert(0,'../bkcmp')
from bkcmp import parse
from nsosym import colourable
D='C:/Users/t198/pnp/scratch-main/og/drafts/ns2b/lv/'
jobs=parse('C:/Users/t198/pnp/scratch-main/og/drafts/ns2/graphs.txt')+parse(D+'T15.txt')+parse(D+'T16.txt')
fails=[ast.literal_eval(l) for l in open('r2scan.log') if l.startswith("('")]
def mind(n,E):
    d=[0]*n
    for a,b in E:d[a]+=1;d[b]+=1
    return min(d)
def ecrit(n,E): return all(colourable(n,E[:i]+E[i+1:]) for i in range(len(E)))
def vcrit(n,E):
    for v in range(n):
        m={u:i for i,u in enumerate(x for x in range(n) if x!=v)}
        if not colourable(n-1,[(m[a],m[b]) for a,b in E if v not in(a,b)]): return False
    return True
cands=[]
import collections
byn=collections.Counter(); byn_md3=collections.Counter(); byn_ec=collections.Counter()
for name,n,m,bad in fails:
    idx=int(name.split('.')[1]); nn,E=jobs[idx]; E=[tuple(e) for e in E]
    assert nn==n
    byn[n]+=1
    if mind(n,E)>=3:
        byn_md3[n]+=1
        if ecrit(n,E):
            byn_ec[n]+=1; cands.append((name,n,m,bad,vcrit(n,E),E))
print('failing graphs by n:',dict(byn)); print('with min degree>=3:',dict(byn_md3)); print('min degree>=3 and edge-critical:',dict(byn_ec))
for c in sorted(cands,key=lambda c:(c[1],c[2]))[:6]: print(c[:5]); 
open('r2cands.txt','w').write('\n'.join('%s n=%d m=%d failing edges %s vertex-critical=%s edges: %s'%(c[0],c[1],c[2],c[3],c[4],' '.join('%d-%d'%e for e in c[5])) for c in cands)+'\n')
