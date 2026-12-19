"""Instantiate the unrestricted interchange theorem with the two archived loops."""
from ledger1212 import table
from pathlib import Path
import sys
def generate(d):
    rows=table(d.parent/'period-1132/exchange.csv')
    cells=[(int(r['x1']),int(r['y1'])) for r in rows]
    assert cells[0]==cells[8]==cells[656]==(3,-8)
    return f"""import Exchange
import Swap

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas KernelMachine
open Reachability Exchange
namespace TwoWalks
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def test (w : Word) (g : Tape) (p : Cell) (h : Side) (q : Cell) (r : Side) : List Cell → Bool
  | [] => decide (p=q ∧ h=r)
  | z::xs => decide (p=z) && test w (inc g z) (neighbour z (dir w g z h)) (dir w g z h) q r xs

theorem sound {{w : Word}} {{g : Tape}} {{p q : Cell}} {{h r : Side}} {{xs : List Cell}}
    (a : test w g p h q r xs = true) : Route w g p h q r xs := by
  induction xs generalizing g p h with
  | nil => simpa [test,Route] using a
  | cons z xs ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at a
    exact ⟨a.1,ih a.2⟩

def u := ExtendC1.rule
def v := ExtendC3.rule
def hub : Cell := (3,-8)
def short : List Cell := {cells[1:8]}
def long : List Cell := {cells[9:656]}

noncomputable def grid := Carrier.check 332 ExtendC3.schedule 1 gridJoin3
theorem reach : Carrier.Chain 332 ExtendC3.schedule 41086 (start 35) grid :=
  Carrier.Chain.join 41085 1 _ _ _ Join3.base (.part _ _ _ rfl (by decide +kernel))
noncomputable def ready := Carrier.stop 332 ExtendC3.schedule grid
noncomputable def prior : Tape := (Carrier.state 35 ready).symbols

theorem begin : orbit v 276085 = Carrier.state 35 ready := by
  have e := Carrier.from_blank ExtendC3.valid reach
  rw [show (Carrier.stop 332 ExtendC3.schedule grid).clock = 276085 by decide +kernel] at e
  exact e

theorem limit : ∀ p, FreeTurn.count v p 276085 ≤ 324 :=
  Balance.measured (b:=⟨-31,-42,71,74⟩) ExtendC3.valid reach (by decide +kernel)

theorem actual : Exchange.At v 276085 hub .west prior := by
  constructor
  · rw [begin];decide +kernel
  · rw [begin];decide +kernel
  · intro z
    have e := FreeTurn.symbol v z 276085
    have b := limit z
    have h : v.turns.length = 332 := Lift.length _ _
    rw [begin,h,Nat.mod_eq_of_lt (by omega)] at e
    exact e.symm

theorem common : Exchange.At u 276085 hub .west prior := by
  have agree : Agrees v u 324 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨a,b,g⟩ := same_history (Balance.covered limit) agree
  exact ⟨a.symm.trans actual.cell,b.symm.trans actual.heading,fun p => (g p).symm.trans (actual.counts p)⟩

theorem shortFirst : Loop u prior hub .west .south .west short :=
  ⟨by decide +kernel,sound (by decide +kernel)⟩

theorem longSecond : Loop u (after prior (hub::short)) hub .west .north .east long :=
  ⟨by decide +kernel,sound (by decide +kernel)⟩

theorem longFirst : Loop v prior hub .west .north .east long :=
  ⟨by decide +kernel,sound (by decide +kernel)⟩

theorem shortSecond : Loop v (after prior (hub::long)) hub .east .south .west short :=
  ⟨by decide +kernel,sound (by decide +kernel)⟩

theorem localTurns :
    Fits u v (inc prior hub) (inc (after prior (hub::long)) hub) short ∧
    Fits u v (inc (after prior (hub::short)) hub) (inc prior hub) long :=
  ((criterion shortFirst longSecond).mp ⟨longFirst,shortSecond⟩).2.2

theorem reunited :
    (orbit u 276742).cell = (orbit v 276742).cell ∧
    (orbit u 276742).heading = (orbit v 276742).heading ∧
    ∀ z, FreeTurn.count u z 276742 = FreeTurn.count v z 276742 :=
  by
    have q := reunion common actual shortFirst longSecond longFirst.1 shortSecond.1
      localTurns.1 localTurns.2 (by decide +kernel)
    dsimp only at q
    rw [show 276085 + short.length + long.length + 3 = 276742 by decide +kernel] at q
    exact q
#print axioms shortFirst
#print axioms longSecond
#print axioms longFirst
#print axioms shortSecond
#print axioms localTurns
#print axioms reunited
end TwoWalks
"""
if __name__=='__main__':Path('TwoWalks.lean').write_text(generate(Path(sys.argv[1])))
