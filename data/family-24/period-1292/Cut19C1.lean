import EightC1
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
namespace Cut19C1
open Reachability EightC1
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def cut (n : Nat) : Word :=
  ⟨(List.range (6*n-3+331)).map (bit n), by
    intro h
    have t := congrArg List.length h
    simp at t⟩
theorem length_cut (n : Nat) : (cut n).turns.length = 6*n-3+331 := by simp [cut]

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
    RawEntry (cut 16) Case181x2.split 284132 Case181x2.frame ∧
    AlignedWalk (cut 16) Case181x2.split 284132 Case181x2.frame ∧
    Highway (fun j => orbit (cut 16) (284132+j)) 1212 (-2,2) := by
  have a : Agrees Case181x2.rule (cut 16) 299 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Case181x2.origin Case181x2.prefix_agrees (by decide)
    (Balance.covered Case181x2.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut16

theorem cut17 :
    Primitive (cut 17) ∧
    RawEntry (cut 17) ExtendC1.split 311977 ExtendC1.frame ∧
    AlignedWalk (cut 17) ExtendC1.split 311977 ExtendC1.frame ∧
    Highway (fun j => orbit (cut 17) (311977+j)) 1292 (-2,-2) := by
  have a : Agrees ExtendC1.rule (cut 17) 331 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend ExtendC1.origin ExtendC1.prefix_agrees (by decide)
    (Balance.covered ExtendC1.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut17

theorem cut18 :
    Primitive (cut 18) ∧
    RawEntry (cut 18) NextC1.split 385004 NextC1.frame ∧
    AlignedWalk (cut 18) NextC1.split 385004 NextC1.frame ∧
    Highway (fun j => orbit (cut 18) (385004+j)) 1372 (-2,2) := by
  have a : Agrees NextC1.rule (cut 18) 380 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend NextC1.origin NextC1.prefix_agrees (by decide)
    (Balance.covered NextC1.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut18

theorem cut19 :
    Primitive (cut 19) ∧
    RawEntry (cut 19) NineteenC1.split 463274 NineteenC1.frame ∧
    AlignedWalk (cut 19) NineteenC1.split 463274 NineteenC1.frame ∧
    Highway (fun j => orbit (cut 19) (463274+j)) 1452 (-2,2) := by
  have a : Agrees NineteenC1.rule (cut 19) 447 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend NineteenC1.origin NineteenC1.prefix_agrees (by decide)
    (Balance.covered NineteenC1.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut19
end Cut19C1
