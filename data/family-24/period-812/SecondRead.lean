import NextFree

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.NextFree
open FreeTurn (Line limit)
set_option maxRecDepth 180000
set_option maxHeartbeats 0

def run7 : List Op := [
  .squares ⟨5,1⟩ 0 0 0 0, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1,
  .right 0, .right 0, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1,
  .right 0, .right 0, .right 1, .left 1, .right 0,
  .squares ⟨5,1⟩ 0 0 0 1, .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 1 2 2,
  .right 1, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0,
  .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 1 1 0 1, .right 1, .left 1,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .right 0, .right 1,
  .squares ⟨1,0⟩ 1 2 2 2, .right 1, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 1 1 0 1, .right 1,
  .left 1, .right 0, .squares ⟨5,1⟩ 0 1 1 1, .right 0, .right 0,
  .right 1, .squares ⟨1,0⟩ 1 2 2 2, .right 1, .left 1, .left 1,
  .right 1, .squares ⟨5,1⟩ 2 2 2 2, .right 2, .left 1, .right 0,
  .squares ⟨5,1⟩ 0 0 0 1, .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 1 3 2,
  .right 1, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0,
  .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 1 1 0 1, .right 1, .left 1,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .right 0, .right 1,
  .squares ⟨1,0⟩ 1 2 2 2, .right 1, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 1 1 0 1, .right 1,
  .left 1, .right 0, .squares ⟨5,1⟩ 0 1 1 1, .right 0, .right 0,
  .right 1, .squares ⟨1,0⟩ 1 2 2 2, .right 1, .left 1, .left 1,
  .right 1, .squares ⟨5,1⟩ 3 2 2 2, .right 3, .right 2, .right 1,
  .squares ⟨1,0⟩ 2 2 1 2, .right 2, .left 4, .right 2, .right 1,
  .squares ⟨1,0⟩ 2 2 1 2, .right 2, .left 4, .left 3, .right 2,
  .squares ⟨5,1⟩ 2 2 2 3, .right 2, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1,
  .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 1 3 2, .right 1,
  .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1,
  .right 0, .squares ⟨5,1⟩ 1 1 0 1, .right 1, .left 1, .right 0,
  .left 0, .left 0, .right 0, .right 0, .squares ⟨5,1⟩ 0 0 0 1,
  .right 0, .squares ⟨4,1⟩ 0 0 0 1, .right 0, .squares ⟨4,1⟩ 1 1 0 1, .left 1,
  .left 1, .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 2 2 2,
  .right 1, .squares ⟨1,0⟩ 1 1 1 2, .left 1, .left 1, .right 1,
  .left 1, .left 1, .right 1, .squares ⟨5,1⟩ 3 2 2 2, .right 3,
  .right 2, .right 1, .left 2, .left 2, .right 1,
  .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨1,0⟩ 0 0 0 1,
  .right 0, .left 1, .right 1, .squares ⟨4,1⟩ 2 2 1 2, .left 2,
  .left 2, .right 1, .squares ⟨5,1⟩ 1 0 0 2, .left 1, .right 0,
  .squares ⟨5,1⟩ 0 0 0 1, .right 0, .right 0, .right 1, .left 1,
  .right 0, .squares ⟨1,0⟩ 0 0 0 1, .left 0, .left 0, .right 0,
  .left 1, .right 1, .left 1, .right 0, .left 0,
  .left 0, .right 0, .squares ⟨1,0⟩ 1 3 2 1, .right 1, .right 0,
  .squares ⟨4,1⟩ 0 0 0 1, .right 0, .squares ⟨4,1⟩ 1 1 0 1, .left 1, .left 1,
  .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 2 2 2, .right 1,
  .left 1, .left 1, .right 1, .squares ⟨5,1⟩ 2 3 2 2, .left 2,
  .right 3, .right 2, .squares ⟨5,1⟩ 2 2 2 3, .right 2, .right 2,
  .left 4, .right 2, .right 2, .left 4, .right 2,
  .squares ⟨1,0⟩ 3 2 1 3, .left 3, .left 2, .right 1, .right 0,
  .squares ⟨4,1⟩ 1 1 0 1, .right 1, .squares ⟨3,1⟩ 2 3 2 2, .right 2, .squares ⟨3,1⟩ 2 3 3 3,
  .left 2, .left 3, .right 3, .squares ⟨1,0⟩ 3 3 4 4, .right 3,
  .squares ⟨1,0⟩ 4 4 3 4, .left 4, .left 4, .right 3, .left 3,
  .right 2, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0,
  .right 0, .right 1, .squares ⟨1,0⟩ 1 1 3 2, .right 1, .left 1,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0,
  .squares ⟨5,1⟩ 1 1 0 1, .right 1, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1,
  .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 2 2 2, .right 1,
  .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1,
  .right 0, .squares ⟨5,1⟩ 1 1 0 1, .right 1, .left 1, .right 0,
  .squares ⟨4,1⟩ 0 1 1 1, .left 0, .right 1, .left 2, .left 3,
  .right 2, .squares ⟨5,1⟩ 4 3 3 3, .left 4, .right 3, .squares ⟨1,0⟩ 3 1 1 4,
  .left 3, .left 1, .right 1, .right 0, .squares ⟨1,0⟩ 0 0 0 1,
  .right 0, .right 1, .squares ⟨4,1⟩ 2 4 3 2, .left 2, .left 4,
  .right 3, .squares ⟨1,0⟩ 4 3 2 4, .left 4, .left 3, .right 2,
  .squares ⟨1,0⟩ 2 1 1 3, .left 2, .left 1, .right 1, .squares ⟨1,0⟩ 0 1 2 2,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨3,1⟩ 1 1 0 1, .right 1,
  .squares ⟨4,1⟩ 2 3 2 2, .left 2, .left 3, .right 2, .squares ⟨5,1⟩ 2 2 2 3,
  .right 2, .left 3, .left 3, .right 2, .right 2,
  .right 2, .squares ⟨1,0⟩ 3 4 3 3, .left 3, .left 4, .right 3,
  .squares ⟨2,0⟩ 4 3 2 4, .left 4, .left 3, .right 2, .squares ⟨1,0⟩ 1 1 2 3,
  .left 1, .right 1, .right 0, .squares ⟨1,0⟩ 0 0 0 1, .right 0,
  .right 1, .squares ⟨4,1⟩ 2 2 3 2, .left 2, .right 2, .squares ⟨5,1⟩ 2 3 3 3,
  .right 2, .squares ⟨1,0⟩ 1 1 2 3, .right 1, .left 2, .left 1,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨4,1⟩ 0 0 0 1, .right 0,
  .squares ⟨4,1⟩ 1 1 0 1, .right 1, .left 1, .left 2, .right 2,
  .squares ⟨1,0⟩ 3 3 2 3, .right 3, .left 3, .left 3, .right 3,
  .squares ⟨1,1⟩ 3 4 4 4, .left 3, .right 4, .left 4, .right 4,
  .right 4, .squares ⟨1,0⟩ 4 2 2 5, .left 4, .right 2, .right 2,
  .right 3, .squares ⟨0,1⟩ 4 4 3 4, .left 4, .right 4, .squares ⟨5,1⟩ 5 4 5 5]

def afterleft : List Op := [
  .fresh .left, .right 4, .squares ⟨2,1⟩ 3 4 4 5, .left 3, .left 4,
  .right 4, .right 3, .squares ⟨2,0⟩ 3 2 2 4, .left 3, .right 2,
  .squares ⟨5,1⟩ 2 2 2 3, .right 2, .right 2, .right 3, .squares ⟨1,0⟩ 3 2 4 4,
  .right 3, .left 3, .right 2, .left 1, .right 0,
  .squares ⟨5,1⟩ 0 0 0 1, .right 0, .right 0, .right 1, .squares ⟨1,0⟩ 1 1 3 2,
  .right 1, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0,
  .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 1 1 0 1, .right 1, .left 1,
  .right 0, .left 0, .left 0, .right 0, .right 0,
  .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨4,1⟩ 0 0 0 1, .right 0, .squares ⟨4,1⟩ 1 1 0 1,
  .left 1, .left 1, .right 0, .right 0, .right 1,
  .squares ⟨1,0⟩ 1 2 2 2, .right 1, .squares ⟨1,0⟩ 1 1 1 2, .left 1, .left 1,
  .right 1, .left 1, .left 1, .right 1, .squares ⟨5,1⟩ 3 2 2 2,
  .right 3, .right 2, .right 1, .left 2, .left 2,
  .right 1, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0,
  .squares ⟨1,0⟩ 0 0 0 1, .right 0, .left 1, .right 1, .squares ⟨4,1⟩ 2 2 1 2,
  .left 2, .left 2, .right 1, .squares ⟨5,1⟩ 1 0 0 2, .left 1,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .right 0, .right 1,
  .left 1, .right 0, .squares ⟨1,0⟩ 0 0 0 1, .left 0, .left 0,
  .right 0, .left 1, .right 1, .left 1, .right 0,
  .left 0, .right 0, .squares ⟨2,0⟩ 1 2 1 1, .right 1, .squares ⟨1,0⟩ 0 0 1 2,
  .right 0, .left 0, .right 0, .right 1, .squares ⟨6,1⟩ 1 2 2 2,
  .right 1, .left 0, .left 1, .right 0, .squares ⟨2,0⟩ 1 3 2 1,
  .right 1, .right 1, .squares ⟨3,1⟩ 1 2 2 2, .right 1, .squares ⟨2,1⟩ 1 2 0 2,
  .left 1, .left 2, .right 0, .squares ⟨5,1⟩ 1 0 1 1, .left 1,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .right 0, .right 1,
  .squares ⟨1,0⟩ 1 1 1 2, .right 1, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1,
  .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 1 1 0 1, .right 1,
  .left 1, .right 0, .left 0, .left 0, .right 0,
  .left 1, .left 2, .right 1, .right 1, .squares ⟨1,0⟩ 2 1 2 2,
  .left 2, .right 1, .squares ⟨4,1⟩ 2 3 2 2, .left 2, .right 3,
  .squares ⟨5,1⟩ 4 3 4 4, .left 4, .right 3, .squares ⟨5,1⟩ 3 2 2 4, .left 3,
  .right 2, .left 1, .right 0, .squares ⟨5,1⟩ 0 0 0 1, .right 0,
  .right 0, .right 1, .squares ⟨1,0⟩ 1 1 3 2, .right 1, .left 1,
  .right 0, .right 0, .right 0, .left 1, .left 1,
  .right 0, .squares ⟨1,0⟩ 2 1 1 1, .left 2, .right 1, .right 3,
  .left 3]

theorem check_left : check .left ⟨7,1⟩ (run7 ++ afterleft) ⟨2325,372⟩ (-1,-2) .west = true := by
  decide +kernel

theorem second_left {w : Word} (n : Nat) (hn : 7 ≤ n) (c : Lift.Compatible (n-2) w)
    (turn : Reachability.letter w (limit (n-2)) = .left) :
    First w (n-2) (372*n-279) (-1,-2) .west := by
  have len : (⟨7,1⟩ : Line).atK (n-7) = n-2+2 := by simp [Compression.Line.atK];omega
  have clk : (⟨2325,372⟩ : Line).atK (n-7) = 372*n-279 := by simp [Compression.Line.atK];omega
  rw [← clk]
  exact conclusion turn.symm c len check_left

#print axioms second_left

def afterright : List Op := [
  .fresh .right, .left 5, .right 3, .squares ⟨1,0⟩ 2 2 1 4, .left 2,
  .left 2, .right 1, .left 1, .right 0, .right 0,
  .right 1, .squares ⟨1,0⟩ 1 2 2 2, .right 1, .squares ⟨6,1⟩ 1 2 2 2, .right 1,
  .left 1, .left 0, .right 0, .squares ⟨1,0⟩ 1 3 2 1, .right 1,
  .right 0, .squares ⟨4,1⟩ 0 0 0 1, .right 0, .squares ⟨5,1⟩ 1 2 1 1, .right 1,
  .squares ⟨3,1⟩ 2 3 2 2, .left 2, .left 3, .right 2, .left 3,
  .left 3, .right 2, .right 2, .squares ⟨3,1⟩ 4 2 2 3, .left 4,
  .right 2, .right 2, .squares ⟨2,0⟩ 5 4 3 3, .left 5, .right 4,
  .fresh .right]

theorem check_right : check .right ⟨7,1⟩ (run7 ++ afterright) ⟨1781,288⟩ (-1,-2) .east = true := by
  decide +kernel

theorem second_right {w : Word} (n : Nat) (hn : 7 ≤ n) (c : Lift.Compatible (n-2) w)
    (turn : Reachability.letter w (limit (n-2)) = .right) :
    First w (n-2) (288*n-235) (-1,-2) .east := by
  have len : (⟨7,1⟩ : Line).atK (n-7) = n-2+2 := by simp [Compression.Line.atK];omega
  have clk : (⟨1781,288⟩ : Line).atK (n-7) = 288*n-235 := by simp [Compression.Line.atK];omega
  rw [← clk]
  exact conclusion turn.symm c len check_right

#print axioms second_right

end TurmiteLean.Highways.SingleRight.Second.Atlas.NextFree
