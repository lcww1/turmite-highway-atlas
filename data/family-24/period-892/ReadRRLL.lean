import Indexed

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
open FreeTurn (Line limit)
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def scriptRRLL : List Op := [
  .squares ⟨6,1⟩ 0 0 0 0, .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1,
  .right 0, .right 0, .left 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1,
  .right 0, .right 0, .right 1, .left 1, .right 0,
  .squares ⟨6,1⟩ 0 0 0 1, .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 1 2 2,
  .right 1, .left 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0,
  .squares ⟨6,1⟩ 0 0 0 1, .right 0, .squares ⟨6,1⟩ 1 1 0 1, .right 1, .left 1,
  .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0, .right 0, .right 1,
  .squares ⟨1,0⟩ 1 2 2 2, .right 1, .left 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1,
  .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0, .squares ⟨6,1⟩ 1 1 0 1, .right 1,
  .left 1, .right 0, .squares ⟨6,1⟩ 0 1 1 1, .right 0, .right 0,
  .right 1, .squares ⟨1,0⟩ 1 2 2 2, .right 1, .left 1, .left 1,
  .right 1, .squares ⟨6,1⟩ 2 2 2 2, .right 2, .left 1, .right 0,
  .squares ⟨6,1⟩ 0 0 0 1, .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 1 3 2,
  .right 1, .left 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0,
  .squares ⟨6,1⟩ 0 0 0 1, .right 0, .squares ⟨6,1⟩ 1 1 0 1, .right 1, .left 1,
  .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0, .right 0, .right 1,
  .squares ⟨1,0⟩ 1 2 2 2, .right 1, .left 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1,
  .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0, .squares ⟨6,1⟩ 1 1 0 1, .right 1,
  .left 1, .right 0, .squares ⟨6,1⟩ 0 1 1 1, .right 0, .right 0,
  .right 1, .squares ⟨1,0⟩ 1 2 2 2, .right 1, .left 1, .left 1,
  .right 1, .squares ⟨6,1⟩ 3 2 2 2, .right 3, .right 2, .right 1,
  .squares ⟨1,0⟩ 2 2 1 2, .right 2, .left 4, .right 2, .right 1,
  .squares ⟨1,0⟩ 2 2 1 2, .right 2, .left 4, .left 3, .right 2,
  .squares ⟨6,1⟩ 2 2 2 3, .right 2, .left 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1,
  .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 1 3 2, .right 1,
  .left 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1,
  .right 0, .squares ⟨6,1⟩ 1 1 0 1, .right 1, .left 1, .right 0,
  .left 0, .left 0, .right 0, .right 0, .squares ⟨6,1⟩ 0 0 0 1,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 1 1 0 1, .left 1,
  .left 1, .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 2 2 2,
  .right 1, .squares ⟨1,0⟩ 1 1 1 2, .left 1, .left 1, .right 1,
  .left 1, .left 1, .right 1, .squares ⟨6,1⟩ 3 2 2 2, .right 3,
  .right 2, .right 1, .left 2, .left 2, .right 1,
  .left 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0, .squares ⟨1,0⟩ 0 0 0 1,
  .right 0, .left 1, .right 1, .squares ⟨5,1⟩ 2 2 1 2, .left 2,
  .left 2, .right 1, .squares ⟨6,1⟩ 1 0 0 2, .left 1, .right 0,
  .squares ⟨6,1⟩ 0 0 0 1, .right 0, .right 0, .right 1, .left 1,
  .right 0, .squares ⟨1,0⟩ 0 0 0 1, .left 0, .left 0, .right 0,
  .left 1, .right 1, .left 1, .right 0, .left 0,
  .left 0, .right 0, .squares ⟨1,0⟩ 1 3 2 1, .right 1, .right 0,
  .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 1 1 0 1, .left 1, .left 1,
  .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 2 2 2, .right 1,
  .left 1, .left 1, .right 1, .squares ⟨6,1⟩ 2 3 2 2, .left 2,
  .right 3, .right 2, .squares ⟨6,1⟩ 2 2 2 3, .right 2, .right 2,
  .left 4, .right 2, .right 2, .left 4, .right 2,
  .squares ⟨1,0⟩ 3 2 1 3, .left 3, .left 2, .right 1, .right 0,
  .squares ⟨5,1⟩ 1 1 0 1, .right 1, .squares ⟨4,1⟩ 2 3 2 2, .right 2, .squares ⟨4,1⟩ 2 3 3 3,
  .left 2, .left 3, .right 3, .squares ⟨1,0⟩ 3 3 4 4, .right 3,
  .squares ⟨1,0⟩ 4 4 3 4, .left 4, .left 4, .right 3, .left 3,
  .right 2, .left 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0,
  .right 0, .right 1, .squares ⟨1,0⟩ 1 1 3 2, .right 1, .left 1,
  .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0,
  .squares ⟨6,1⟩ 1 1 0 1, .right 1, .left 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1,
  .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 2 2 2, .right 1,
  .left 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0, .squares ⟨6,1⟩ 0 0 0 1,
  .right 0, .squares ⟨6,1⟩ 1 1 0 1, .right 1, .left 1, .right 0,
  .squares ⟨5,1⟩ 0 1 1 1, .left 0, .right 1, .left 2, .left 3,
  .right 2, .squares ⟨6,1⟩ 4 3 3 3, .left 4, .right 3, .squares ⟨1,0⟩ 3 1 1 4,
  .left 3, .left 1, .right 1, .right 0, .squares ⟨1,0⟩ 0 0 0 1,
  .right 0, .right 1, .squares ⟨5,1⟩ 2 4 3 2, .left 2, .left 4,
  .right 3, .squares ⟨1,0⟩ 4 3 2 4, .left 4, .left 3, .right 2,
  .squares ⟨1,0⟩ 2 1 1 3, .left 2, .left 1, .right 1, .squares ⟨1,0⟩ 0 1 2 2,
  .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0, .squares ⟨4,1⟩ 1 1 0 1, .right 1,
  .squares ⟨5,1⟩ 2 3 2 2, .left 2, .left 3, .right 2, .squares ⟨6,1⟩ 2 2 2 3,
  .right 2, .left 3, .left 3, .right 2, .right 2,
  .right 2, .squares ⟨1,0⟩ 3 4 3 3, .left 3, .left 4, .right 3,
  .squares ⟨2,0⟩ 4 3 2 4, .left 4, .left 3, .right 2, .squares ⟨1,0⟩ 1 1 2 3,
  .left 1, .right 1, .right 0, .squares ⟨1,0⟩ 0 0 0 1, .right 0,
  .right 1, .squares ⟨5,1⟩ 2 2 3 2, .left 2, .right 2, .squares ⟨6,1⟩ 2 3 3 3,
  .right 2, .squares ⟨1,0⟩ 1 1 2 3, .right 1, .left 2, .left 1,
  .right 0, .squares ⟨6,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0,
  .squares ⟨5,1⟩ 1 1 0 1, .right 1, .left 1, .left 2, .right 2,
  .squares ⟨1,0⟩ 3 3 2 3, .right 3, .left 3, .left 3, .right 3,
  .squares ⟨2,1⟩ 3 4 4 4, .left 3, .right 4, .left 4, .right 4,
  .right 4, .squares ⟨1,0⟩ 4 2 2 5, .left 4, .right 2, .right 2,
  .right 3, .squares ⟨1,1⟩ 4 4 3 4, .left 4, .right 4, .squares ⟨6,1⟩ 5 4 5 5,
  .fresh 0 .right, .left 5, .right 3, .squares ⟨1,0⟩ 2 2 1 4, .left 2,
  .left 2, .right 1, .left 1, .right 0, .right 0,
  .right 1, .squares ⟨1,0⟩ 1 2 2 2, .right 1, .squares ⟨7,1⟩ 1 2 2 2, .right 1,
  .left 1, .left 0, .right 0, .squares ⟨1,0⟩ 1 3 2 1, .right 1,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨6,1⟩ 1 2 1 1, .right 1,
  .squares ⟨4,1⟩ 2 3 2 2, .left 2, .left 3, .right 2, .left 3,
  .left 3, .right 2, .right 2, .squares ⟨4,1⟩ 4 2 2 3, .left 4,
  .right 2, .right 2, .squares ⟨2,0⟩ 5 4 3 3, .left 5, .right 4,
  .fresh 0 .right, .fresh 1 .right, .left 5, .left 4, .right 3,
  .squares ⟨4,1⟩ 3 3 3 4, .left 3, .left 3, .right 3, .left 4,
  .left 4, .right 4, .fresh 0 .right, .left 4, .left 4,
  .left 3, .fresh 1 .right, .fresh 1 .right, .left 3, .left 4,
  .left 5, .fresh 2 .left, .left 3, .left 4, .left 5,
  .fresh 3 .left, .left 3, .left 4, .left 5]

theorem checkedRRLL : check [.right,.right,.left,.left] ⟨8,1⟩ scriptRRLL ⟨2112,292⟩ (-2,-2) .north = true := by
  exact Indexed.sound (by decide +kernel)

theorem nextRRLL {w : Word} (n : Nat) (hn : 8 ≤ n) (c : Lift.Compatible (n-2) w)
    (free : ∀ j < 4, Reachability.letter w (limit (n-2)+j) = ([.right,.right,.left,.left] : List Rotor)[j]?.getD .left) :
    First [.right,.right,.left,.left] w (n-2) (292*n-224) (-2,-2) .north := by
  have len : (⟨8,1⟩ : Line).atK (n-8) = n-2+2 := by simp [Compression.Line.atK];omega
  have clk : (⟨2112,292⟩ : Line).atK (n-8) = 292*n-224 := by simp [Compression.Line.atK];omega
  rw [← clk]
  exact conclusion (f:=[.right,.right,.left,.left]) free c len checkedRRLL

#print axioms nextRRLL
end TurmiteLean.Highways.SingleRight.Second.Atlas.FreeRanks
