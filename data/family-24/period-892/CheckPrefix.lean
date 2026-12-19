import TurmiteLean.Completion
import TurmiteLean.CarrierJoin
import Diversity

/-! A k-letter comparison of cyclic words suffices even when the
source is a padded word and the witness wraps several times. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.CheckPrefix
open Reachability

def matchesAt (w v : Word) (k : Nat) :=
  (List.range k).all fun j => decide (letter w j = letter v j)

theorem sound {w v : Word} {k : Nat} (h : matchesAt w v k = true) : Agrees w v k := by
  simp only [matchesAt,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  exact h

#print axioms sound
end TurmiteLean.Highways.SingleRight.Second.Atlas.CheckPrefix
