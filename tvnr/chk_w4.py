from sim import *
L=parse('../w4list/W4List.lean'); print(len(L),wf(4,False,L))
for n in (1,2,3,4):
    bad=sum(answer(n,4,m,L)!=threeCol(n,m) for m in graphs(n)); print(n,'disagree',bad,flush=True)
