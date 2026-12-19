"""Generate the three finite observations for a competing period."""
from pathlib import Path
import sys,csv
import small,compact
def make(w,t,p):
    root='Snap'+str(p)
    v=w+'L'
    x,y,h,r,o,_=small.datum(v,t)
    _,_,_,m,_,_=small.datum(v,t+p//2)
    _,_,_,u,_,_=small.datum(v,t+p)
    k=len(v)
    a,b,c,d=compact.bounds(v,t+p)
    ids=[j for j,l in enumerate(v) if l=='R']
    x=y=h=0
    g={};patch=set()
    for i in range(t+p):
        z=g.get((x,y),0)
        if i>=t:patch.add((x,y))
        g[x,y]=z+1
        h=(h+(1 if v[z]=='R' else -1))%4
        x+=[0,1,0,-1][h]
        y+=[1,0,-1,0][h]
    assert max(g.values())==k-1
    return f'''import CheckPrefix
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine
set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part run{root} {k} 0x{small.table(v):x} {o} "" 16384 {r}
#last_grid grid{root} run{root}

namespace {root}
def rule := Lift.literal {k-1} {ids}
def schedule := 0x{small.table(v):x}
def cells : List Cell := {sorted(patch)}
theorem valid : Carrier.Law rule {k} schedule :=
  Lift.checked (k:={k-1}) (rs:={ids}) (by decide +kernel)
theorem base : Carrier.Chain {k} schedule {r} (start {o}) grid{root} := run{root}
noncomputable def mid := Carrier.check {k} schedule {m-r} grid{root}
noncomputable def fin := Carrier.check {k} schedule {u-r} grid{root}
theorem middle : Carrier.Chain {k} schedule {m} (start {o}) mid :=
  Carrier.Chain.join {r} {m-r} _ _ _ base (.part _ _ _ rfl (by decide +kernel))
theorem last : Carrier.Chain {k} schedule {u} (start {o}) fin :=
  Carrier.Chain.join {r} {u-r} _ _ _ base (.part _ _ _ rfl (by decide +kernel))
noncomputable def first := Carrier.stop {k} schedule grid{root}
noncomputable def half := Carrier.stop {k} schedule mid
noncomputable def finalGrid := Carrier.stop {k} schedule fin
theorem begin_state : orbit rule {t} = Carrier.state {o} first := by
  have e := Carrier.from_blank valid base
  rw [show (Carrier.stop {k} schedule grid{root}).clock = {t} by decide +kernel] at e
  exact e
theorem half_state : orbit rule {t+p//2} = Carrier.state {o} half := by
  have e := Carrier.from_blank valid middle
  rw [show (Carrier.stop {k} schedule mid).clock = {t+p//2} by decide +kernel] at e
  exact e
theorem end_state : orbit rule {t+p} = Carrier.state {o} finalGrid := by
  have e := Carrier.from_blank valid last
  rw [show (Carrier.stop {k} schedule fin).clock = {t+p} by decide +kernel] at e
  exact e
theorem bounded : ∀ z, FreeTurn.count rule z {t+p} ≤ {k-1} :=
  Balance.measured (b:=⟨{a},{b},{c},{d}⟩) valid last (by decide +kernel)
#print axioms begin_state
#print axioms half_state
#print axioms end_state
#print axioms bounded
end {root}
'''
if __name__=='__main__':
    for q in csv.DictReader((Path(sys.argv[1])/'obstructions.csv').open()):
        Path('Snap'+q['period']+'.lean').write_text(make(q['rule'],int(q['T']),int(q['period'])))
