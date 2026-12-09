from spsim import *
out=[]
P=lambda s:(print(s),out.append(s))
P('\nFamily C: top E-supported layer l=C(v,2)-2 (two same-colour pairs = exactly the petals): error = 2/(C(v,2)C(v-2,2)) independent of c once c>=v-2; ratio = c^2*error. Smallest k with ratio>1:')
for v in range(4,13):
    err=Fr(2,comb(v,2)*comb(v-2,2)); c=max(2,v-2)
    # verify with formula
    tl=tallies(v,c); l=comb(v,2)-2; assert Fr(tl[l][1],tl[l][0])==err
    c0=2
    while c0*c0*err<=1: c0+=1
    P('v=%d error=%s; ratio>1 needs k-1>=%d colours (k=%d), ratio there %s; at k=v ratio %s (%.4f)'%(v,err,c0,c0+1,c0*c0*err,Fr((v-1)**2)*err,float((v-1)**2*err)))
P('\nFixed c, modal layer (largest T) and best layer l>0, v up to 24')
for c in (2,3,4):
    for v in (6,8,12,16,20,24):
        tl=tallies(v,c); lm=max(tl,key=lambda l:tl[l][0]); t,e=tl[lm]
        r=[(Fr(tl[l][1],tl[l][0])*c*c,l) for l in tl if l>0 and tl[l][1]]
        rb=max(r)
        P('c=%d v=%d modal layer %d ratio %.4f ; max ratio over l>0: %.4f at l=%d'%(c,v,lm,float(Fr(e,t)*c*c),float(rb[0]),rb[1]))
open('results.txt','a').write('\n'.join(out)+'\n')
