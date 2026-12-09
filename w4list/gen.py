rules=[]; names={}
def add(name, ctor):
    rules.append((name,ctor)); names[name]=len(rules); return name
def R(x): return names[x]
add('E34',('E',3,4)); add('eq34',('eq',3,4)); add('eq31',('eq',3,1)); add('eq32',('eq',3,2))
# prev placeholders resolved later: ctor ('prev','Elim_c_d_e')
for c in range(3):
  for d in range(3):
    b=f'{c}{d}'
    for e in range(3): add(f'P{b}{e}',('prev',f'El{b}{e}'))
    for e in range(3): add(f'nP{b}{e}',('not',f'P{b}{e}'))
    for e in range(3):
      o=[k for k in range(3) if k!=e]
      add(f'F1{b}{e}',('and',f'nP{b}{e}',f'P{b}{o[0]}'))
      add(f'F{b}{e}',('and',f'F1{b}{e}',f'P{b}{o[1]}'))
    for e in range(3):
      add(f'Ra{b}{e}',('and','eq34',f'F{b}{e}')); add(f'R{b}{e}',('ex',3,f'Ra{b}{e}'))
      add(f'Na{b}{e}',('and','E34',f'R{b}{e}')); add(f'X{b}{e}',('ex',4,f'Na{b}{e}'))
    for e in range(3):
      s=[]
      if e!=c: s.append('eq31')
      if e!=d: s.append('eq32')
      cur=f'P{b}{e}'
      if len(s)==2: add(f'S{b}{e}',('or','eq31','eq32')); s=[f'S{b}{e}']
      for t in s: add(f'Ob{b}{e}',('or',cur,t)); cur=f'Ob{b}{e}'
      add(f'El{b}{e}',('or',cur,f'X{b}{e}'))
for c in range(3):
  for d in range(3):
    b=f'{c}{d}'
    add(f'Ca{b}',('and',f'El{b}0',f'El{b}1')); add(f'Cb{b}',('and',f'Ca{b}',f'El{b}2')); add(f'Contra{b}',('ex',3,f'Cb{b}'))
cur='Contra00'; k=0
for c in range(3):
  for d in range(3):
    if (c,d)==(0,0): continue
    k+=1; add(f'A{k}',('and',cur,f'Contra{c}{d}')); cur=f'A{k}'
add('Refuted',('or',cur,cur)) if False else None
add('Ex2',('ex',2,cur)); add('Ex1',('ex',1,'Ex2')); add('Last',('not','Ex1'))
def r(x): return str(names[x])
out=[]
for n,c in rules:
  t=c[0]
  if t in('E','eq'): out.append(f'.{t} {c[1]} {c[2]}')
  elif t in('and','or'): out.append(f'.{t} {r(c[1])} {r(c[2])}')
  elif t=='ex': out.append(f'.ex {c[1]} {r(c[2])}')
  elif t=='not': out.append(f'.not {r(c[1])}')
  elif t=='prev': out.append(f'.prev {r(c[1])}')
body=',\n  '.join(', '.join(out[i:i+6]) for i in range(0,len(out),6)) if False else ',\n  '.join(out[i] if False else ', '.join(out[i:i+6]) for i in range(0,len(out),6))
open('W4List.lean','w').write(f'''import PEqualNP.Defs.UniformTemplate

namespace W4List
open PEqualNP.UniformTemplate

/-- width-4 order-free rule list: digits 1=x, 2=y (branch pair), 3=v, 4=u -/
def w4List : List Rule := [
  {body}]

set_option maxRecDepth 100000 in
example : w4List.length = {len(rules)} := by rfl
set_option maxRecDepth 100000 in
example : WellFormed 4 false w4List = true := by decide +kernel

end W4List
''')
print(len(rules))
