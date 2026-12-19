"""Check one complete competing prefix per reference length."""
from pathlib import Path
import small,compact,csv,sys
def module(row):
    w=row['rule'];n=int(row['n']);t=int(row['T'])
    p=n*56-52
    v=w+'L';k=len(v)
    x,y,h,r,o,_=small.datum(v,t)
    a,b,c=(int(row[q])for q in 'abc')
    nums=','.join(map(str,(a,b,c,n-2-a,n-4-b,n-6-c)))
    orient=['east','south','west','north'][h]
    dx,dy=[(2,-2),(-2,-2),(-2,2),(2,2)][h]
    box=','.join(map(str,compact.bounds(v,t)))
    ids=[j for j,l in enumerate(v) if l=='R']
    return f'''import Lift21
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine
set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part chain{p} {k} 0x{small.table(v):x} {o} "" 16384 {r}
#last_grid grid{p} chain{p}

namespace Rival{p}
def rule := Lift.literal {k-1} {ids}
def split : SingleRight.Split {n-2} := ⟨{nums},rfl,rfl,rfl⟩
def frame : Frame := ⟨({x},{y}),.{orient}⟩
def schedule := 0x{small.table(v):x}
theorem valid : Carrier.Law rule {k} schedule :=
  Lift.checked (k:={k-1}) (rs:={ids}) (by decide +kernel)
theorem chain : Carrier.Chain {k} schedule {r} (start {o}) grid{p} := chain{p}
theorem bounded : ∀ z, FreeTurn.count rule z {t} ≤ {k-1} :=
  Balance.measured (b:=⟨{box}⟩) valid chain (by decide +kernel)

theorem entered : Twenty.Lifted.Entry rule {t} frame split :=
  Twenty.Lifted.gate_entry (b:=160) valid chain (by decide +kernel)

theorem compatible : Twenty.Lifted.Compatible {n-2} rule := by
  have h : Reachability.Agrees rule (word {n-2}) {n*4} := CheckPrefix.sound (by decide +kernel)
  intro j hj
  have e := h j hj
  unfold Reachability.letter at e
  rw [word_length] at e
  exact e

theorem all (v : Word) (e : Reachability.Agrees rule v {k-1}) :
    Highway (fun i => orbit v ({t}+i)) {p} ({dx},{dy}) := by
  obtain ⟨a,c⟩ := Twenty.Lifted.transfer entered compatible bounded (by decide)
    (by rw [rule,Lift.length];decide) e
  exact Twenty.Lifted.carried (d:=split) (F:=frame)
    (fun h => by have eq := congrArg SingleRight.Split.a h; revert eq; decide) a c
#print axioms all
end Rival{p}
'''
if __name__=='__main__':
    for r in csv.DictReader(open(sys.argv[1])):
        Path('Rival'+r['period']+'.lean').write_text(module(r))
