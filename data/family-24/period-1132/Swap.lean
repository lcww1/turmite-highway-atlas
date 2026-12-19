import ExtendC1
import ExtendC3

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine Reachability
set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runJoin1 332 0x1001101201301400000000100200300000000000000100200300400500000100200000100200300400000100000100000000100000100200000100200000000100000000000100200300400000000100200000100000000100200000000100200300400500600000100000000000100000000000000000000000100000000000000100200300400500000100200000000000100200300400500000000100000100200000100000100200300000000100000100000000000100000000000000100200300000000100200300000100000000100000000100200300000100200300400000000100200300400500600700000100200300400500000000100000000100200300400000100000100000000100200300400000000000100200300000100000000100200300400500600700800000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 35 "" 16384 41085
#last_grid gridJoin1 runJoin1
namespace Join1
open ExtendC1
theorem base : Carrier.Chain 332 schedule 41085 (start 35) gridJoin1 := runJoin1
noncomputable def mid := Carrier.check 332 schedule 277 gridJoin1
theorem chain : Carrier.Chain 332 schedule 41362 (start 35) mid :=
  Carrier.Chain.join 41085 277 _ _ _ base (.part _ _ _ rfl (by decide +kernel))
noncomputable def finish := Carrier.stop 332 schedule mid
theorem early : orbit rule 276083 = Carrier.state 35 (Carrier.stop 332 schedule gridJoin1) := by
  have e := Carrier.from_blank valid base
  rw [show (Carrier.stop 332 schedule gridJoin1).clock = 276083 by decide +kernel] at e
  exact e
theorem late : orbit rule 276744 = Carrier.state 35 finish := by
  have e := Carrier.from_blank valid chain
  rw [show (Carrier.stop 332 schedule mid).clock = 276744 by decide +kernel] at e
  exact e
theorem bound : ∀ p, FreeTurn.count rule p 276744 ≤ 327 :=
  Balance.measured (b:=⟨-31,-42,71,74⟩) valid chain (by decide +kernel)
theorem branch : (orbit rule 276086).cell = (3,-9) := by
  rw [orbit,orbit,orbit,early]
  decide +kernel
theorem near : (orbit rule 276742).cell = (3,-9) ∧
    (orbit rule 276742).heading = .south ∧ (orbit rule 276743).cell = (4,-9) := by
  have h := Carrier.sound valid chain (Carrier.start_good rule 35)
  unfold Carrier.Good at h
  rw [show mid.clock = 276742 by decide +kernel] at h
  rw [show orbit rule 276743 = step rule (orbit rule 276742) from rfl,
    h]
  decide +kernel
end Join1

#carrier_part runJoin3 332 0x1001101201301401500000000100200000000000000100200300400500000100200000100200300400000100000100000000100000100200000100200000000100000000000100200300400000000100200000100000000100200000000100200300400500600000100000000000100000000000000000000000100000000000000100200300400500000100200000000000100200300400500000000100000100200000100000100200300000000100000100000000000100000000000000100200300000000100200300000100000000100000000100200300000100200300400000000100200300400500600700000100200300400500000000100000000100200300400000100000100000000100200300400000000000100200300000100000000100200300400500600700800000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 35 "" 16384 41085
#last_grid gridJoin3 runJoin3
namespace Join3
open ExtendC3
theorem base : Carrier.Chain 332 schedule 41085 (start 35) gridJoin3 := runJoin3
noncomputable def mid := Carrier.check 332 schedule 277 gridJoin3
theorem chain : Carrier.Chain 332 schedule 41362 (start 35) mid :=
  Carrier.Chain.join 41085 277 _ _ _ base (.part _ _ _ rfl (by decide +kernel))
noncomputable def finish := Carrier.stop 332 schedule mid
theorem early : orbit rule 276083 = Carrier.state 35 (Carrier.stop 332 schedule gridJoin3) := by
  have e := Carrier.from_blank valid base
  rw [show (Carrier.stop 332 schedule gridJoin3).clock = 276083 by decide +kernel] at e
  exact e
theorem late : orbit rule 276744 = Carrier.state 35 finish := by
  have e := Carrier.from_blank valid chain
  rw [show (Carrier.stop 332 schedule mid).clock = 276744 by decide +kernel] at e
  exact e
theorem bound : ∀ p, FreeTurn.count rule p 276744 ≤ 327 :=
  Balance.measured (b:=⟨-31,-42,71,74⟩) valid chain (by decide +kernel)
theorem branch : (orbit rule 276086).cell = (3,-7) := by
  rw [orbit,orbit,orbit,early]
  decide +kernel
theorem near : (orbit rule 276742).cell = (3,-9) ∧
    (orbit rule 276742).heading = .south ∧ (orbit rule 276743).cell = (4,-9) := by
  have h := Carrier.sound valid chain (Carrier.start_good rule 35)
  unfold Carrier.Good at h
  rw [show mid.clock = 276740 by decide +kernel] at h
  rw [show orbit rule 276743 = step rule (orbit rule 276742) from rfl,
    orbit,orbit,h]
  decide +kernel
end Join3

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
