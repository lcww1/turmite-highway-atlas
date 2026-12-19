"""Certify the two 327-letter prefixes which part and meet on a blank tape."""
from pathlib import Path
import small,compact,sys,csv
def source(d):
    q=list(csv.DictReader((d/'extra.csv').open()))
    s="""import ExtendC1
import ExtendC3

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine Reachability
set_option maxRecDepth 200000
set_option maxHeartbeats 0
"""
    for i in [1,3]:
        r=next(z for z in q if z['source']=='startC'+str(i))
        v=r['rule']+'L';assert len(v)==332
        _,_,_,b,o,_=small.datum(v,276083)
        _,_,_,a,_,_=small.datum(v,276744)
        box=','.join(map(str,compact.bounds(v,276744)))
        s+=f"""
#carrier_part runJoin{i} 332 0x{small.table(v):x} {o} "" 16384 {b}
#last_grid gridJoin{i} runJoin{i}
namespace Join{i}
open ExtendC{i}
theorem base : Carrier.Chain 332 schedule {b} (start {o}) gridJoin{i} := runJoin{i}
noncomputable def mid := Carrier.check 332 schedule {a-b} gridJoin{i}
theorem chain : Carrier.Chain 332 schedule {a} (start {o}) mid :=
  Carrier.Chain.join {b} {a-b} _ _ _ base (.part _ _ _ rfl (by decide +kernel))
noncomputable def finish := Carrier.stop 332 schedule mid
theorem early : orbit rule 276083 = Carrier.state {o} (Carrier.stop 332 schedule gridJoin{i}) := by
  have e := Carrier.from_blank valid base
  rw [show (Carrier.stop 332 schedule gridJoin{i}).clock = 276083 by decide +kernel] at e
  exact e
theorem late : orbit rule 276744 = Carrier.state {o} finish := by
  have e := Carrier.from_blank valid chain
  rw [show (Carrier.stop 332 schedule mid).clock = 276744 by decide +kernel] at e
  exact e
theorem bound : ∀ p, FreeTurn.count rule p 276744 ≤ 327 :=
  Balance.measured (b:=⟨{box}⟩) valid chain (by decide +kernel)
theorem branch : (orbit rule 276086).cell = (3,{-9 if i==1 else -7}) := by
  rw [orbit,orbit,orbit,early]
  decide +kernel
theorem near : (orbit rule 276742).cell = (3,-9) ∧
    (orbit rule 276742).heading = .south ∧ (orbit rule 276743).cell = (4,-9) := by
  have h := Carrier.sound valid chain (Carrier.start_good rule {o})
  unfold Carrier.Good at h
  rw [show mid.clock = {276742 if i==1 else 276740} by decide +kernel] at h
  rw [show orbit rule 276743 = step rule (orbit rule 276742) from rfl,
    {('' if i==1 else 'orbit,orbit,')}h]
  decide +kernel
end Join{i}
"""
    return s+"""
namespace Swap
deriving instance DecidableEq for Grid
theorem same : Join1.finish = Join3.finish := by decide +kernel

theorem counts (p : Cell) :
    FreeTurn.count ExtendC1.rule p 276742 = FreeTurn.count ExtendC3.rule p 276742 := by
  have r : (orbit ExtendC1.rule 276744).symbols p = (orbit ExtendC3.rule 276744).symbols p := by
    rw [Join1.late,Join3.late,same]
  have b := Join1.bound p
  have c := Join3.bound p
  rw [FreeTurn.symbol,FreeTurn.symbol,ExtendC1.rule,ExtendC3.rule,Lift.length,Lift.length] at r
  rw [← ExtendC1.rule,← ExtendC3.rule] at r
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at r
  have expand (w : Word) : FreeTurn.count w p 276744 = FreeTurn.count w p 276742 +
      (if p = (orbit w 276742).cell then 1 else 0) +
      (if p = (orbit w 276743).cell then 1 else 0) := rfl
  rw [expand ExtendC1.rule,expand ExtendC3.rule,
    Join1.near.1,Join3.near.1,Join1.near.2.2,Join3.near.2.2] at r
  omega

theorem exchange (u v : Word)
    (a : Agrees ExtendC1.rule u 327) (b : Agrees ExtendC3.rule v 327) :
    (orbit u 276086).cell ≠ (orbit v 276086).cell ∧
    (orbit u 276742).cell = (orbit v 276742).cell ∧
    (orbit u 276742).heading = (orbit v 276742).heading ∧
    ∀ p, FreeTurn.count u p 276742 = FreeTurn.count v p 276742 := by
  have h (T : Nat) (ht : T ≤ 276744) : Covers ExtendC1.rule T 327 :=
    fun i hi => Balance.covered Join1.bound i (by omega)
  have g (T : Nat) (ht : T ≤ 276744) : Covers ExtendC3.rule T 327 :=
    fun i hi => Balance.covered Join3.bound i (by omega)
  obtain ⟨x,y,c⟩ := same_history (h 276742 (by decide)) a
  obtain ⟨e,f,d⟩ := same_history (g 276742 (by decide)) b
  refine ⟨?_,?_,?_,fun p => (c p).symm.trans ((counts p).trans (d p))⟩
  · rw [← (same_history (h _ (by decide)) a).1,← (same_history (g _ (by decide)) b).1,
      Join1.branch,Join3.branch]
    decide
  · rw [← x,← e,Join1.near.1,Join3.near.1]
  · rw [← y,← f,Join1.near.2.1,Join3.near.2.1]
#print axioms exchange
end Swap
"""
if __name__=='__main__':Path("Swap.lean").write_text(source(Path(sys.argv[1])))
