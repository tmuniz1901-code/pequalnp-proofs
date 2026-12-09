# parity core, r=3, ordered. digits: 1=x, 2=y, 3=z.  apex = vertex 0 (least), charge(v) = E(v,0).
rules=[];N={}
def add(nm,c): rules.append(c); N[nm]=len(rules)
add('E12',('E',1,2)); add('lt21',('lt',2,1)); add('lt12',('lt',1,2)); add('eq12',('eq',1,2))
add('lt23',('lt',2,3)); add('lt31',('lt',3,1))
add('nz2',('ex',1,N['lt12'])) if False else None
# Zero(y) in digit 2: no x<y
add('Nz2',('ex',1,N['lt12'])); add('Z2',('not',N['Nz2']))
add('Ch',('ex',2,None))  # placeholder
rules.pop(); del N['Ch']
add('ChA',('and',N['E12'],N['Z2'])); add('Ch',('ex',2,N['ChA']))      # Charge(x)=E(x,0)
add('Bt',('and',N['lt23'],N['lt31'])); add('Bw',('ex',3,N['Bt']))     # y<z<x, as relation of (x,y)
add('nBw',('not',N['Bw'])); add('Pred',('and',N['lt21'],N['nBw']))     # y = x-1
add('PP',('prev',None))  # prev Par (patched below)
add('PPe',('and',N['eq12'],N['PP'])); add('ParY',('ex',1,N['PPe']))    # Par renamed to digit 2
add('TA',('and',N['Pred'],N['ParY'])); add('T',('ex',2,N['TA']))       # Par(x-1)
add('nT',('not',N['T'])); add('nCh',('not',N['Ch']))
add('X1',('and',N['Ch'],N['nT'])); add('X2',('and',N['nCh'],N['T'])); add('Par',('or',N['X1'],N['X2']))
rules[N['PP']-1]=('prev',N['Par'])
add('Nl',('ex',2,N['lt12']))      # exists y>x
# NOT Nl' : Last(x) = not exists y with x<y
add('Last',('not',N['Nl']))
add('PL',('and',N['Last'],N['Par'])); add('Odd',('ex',1,N['PL'])); add('Acc',('not',N['Odd']))
# order-checked: Acc must be last rule
