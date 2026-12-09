import sys, collections
sys.path.insert(0,'../bkcmp')
from bkcmp import parse, mk
from nsosym import colourable
D='C:/Users/t198/pnp/scratch-main/og/drafts/ns2b/lv/'
def ecrit(n,E): return all(colourable(n,E[:i]+E[i+1:]) for i in range(len(E)))
def mind(n,E):
    d=[0]*n
    for a,b in E: d[a]+=1;d[b]+=1
    return min(d)
for tag,f in [('T15','T15.txt'),('T16','T16.txt')]:
    G=parse(D+f); res=[l.split('|') for l in open('../bkcmp/res_%s.txt'%tag) if '|' in l]
    W=[];
    for r in res:
        t=[x.strip() for x in r]
        if t[4]=='3': W.append(int(t[0].split('.')[1]))
    ok=[i for i in W if mind(*G[i-1])>=3 and ecrit(*G[i-1])]
    print(tag,'graphs',len(G),'edge-rooted forcing depth 3:',len(W),'; of these min-degree-3 and edge-critical:',len(ok),'; min-degree>=3 only:',sum(mind(*G[i-1])>=3 for i in W))
# n=12..14
G=parse('C:/Users/t198/pnp/scratch-main/og/drafts/ns2/graphs.txt')
rows=[l.split('|') for l in open('../bkcmp/results.txt') if l.startswith('G1')][:43]
W=[(r[0].strip()) for r in rows if r[6].strip()=='3']
print('n=12..14 graphs:',len(rows),'edge-rooted forcing depth 3:',W)
print('G14.6 edges match ns2 list:', sorted(map(tuple,[e for n,e in G if n==14][5]))==sorted([(0,10),(0,11),(0,12),(0,13),(1,7),(1,9),(1,11),(1,13),(2,6),(2,8),(2,10),(2,12),(3,6),(3,7),(3,12),(3,13),(4,5),(4,9),(4,10),(4,13),(5,8),(5,11),(5,12),(6,9),(6,11),(7,8),(7,10),(8,9)]))
