import SixB1
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
namespace CutB1
open Reachability SixB1
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def cut (n : Nat) : Word :=
  ⟨(List.range (6*n-3+231)).map (bit n), by
    intro h
    have t := congrArg List.length h
    simp at t⟩
theorem length_cut (n : Nat) : (cut n).turns.length = 6*n-3+231 := by simp [cut]

theorem cut12 :
    Primitive (cut 12) ∧
    RawEntry (cut 12) Order265.split 22230 Order265.frame ∧
    AlignedWalk (cut 12) Order265.split 22230 Order265.frame ∧
    Highway (fun j => orbit (cut 12) (22230+j)) 892 (2,-2) := by
  have a : Agrees Order265.rule (cut 12) 133 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Order265.origin Order265.prefix_agrees (by decide)
    (Balance.covered Order265.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut12

theorem cut13 :
    Primitive (cut 13) ∧
    RawEntry (cut 13) Carry13x265.split 115283 Carry13x265.frame ∧
    AlignedWalk (cut 13) Carry13x265.split 115283 Carry13x265.frame ∧
    Highway (fun j => orbit (cut 13) (115283+j)) 972 (2,2) := by
  have a : Agrees Carry13x265.rule (cut 13) 227 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Carry13x265.origin Carry13x265.prefix_agrees (by decide)
    (Balance.covered Carry13x265.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut13

theorem cut14 :
    Primitive (cut 14) ∧
    RawEntry (cut 14) Carry14x265.split 46650 Carry14x265.frame ∧
    AlignedWalk (cut 14) Carry14x265.split 46650 Carry14x265.frame ∧
    Highway (fun j => orbit (cut 14) (46650+j)) 1052 (2,-2) := by
  have a : Agrees Carry14x265.rule (cut 14) 181 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Carry14x265.origin Carry14x265.prefix_agrees (by decide)
    (Balance.covered Carry14x265.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut14

theorem cut15 :
    Primitive (cut 15) ∧
    RawEntry (cut 15) Shared15x265.split 231227 Shared15x265.frame ∧
    AlignedWalk (cut 15) Shared15x265.split 231227 Shared15x265.frame ∧
    Highway (fun j => orbit (cut 15) (231227+j)) 1132 (2,2) := by
  have a : Agrees Shared15x265.rule (cut 15) 268 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Shared15x265.origin Shared15x265.prefix_agrees (by decide)
    (Balance.covered Shared15x265.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut15

theorem cut16 :
    Primitive (cut 16) ∧
    RawEntry (cut 16) Case181x1.split 185496 Case181x1.frame ∧
    AlignedWalk (cut 16) Case181x1.split 185496 Case181x1.frame ∧
    Highway (fun j => orbit (cut 16) (185496+j)) 1212 (-2,2) := by
  have a : Agrees Case181x1.rule (cut 16) 299 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Case181x1.origin Case181x1.prefix_agrees (by decide)
    (Balance.covered Case181x1.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut16

theorem cut17 :
    Primitive (cut 17) ∧
    RawEntry (cut 17) ExtendB1.split 366724 ExtendB1.frame ∧
    AlignedWalk (cut 17) ExtendB1.split 366724 ExtendB1.frame ∧
    Highway (fun j => orbit (cut 17) (366724+j)) 1292 (-2,2) := by
  have a : Agrees ExtendB1.rule (cut 17) 331 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend ExtendB1.origin ExtendB1.prefix_agrees (by decide)
    (Balance.covered ExtendB1.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut17
end CutB1
