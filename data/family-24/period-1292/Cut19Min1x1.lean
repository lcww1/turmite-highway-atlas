import EightMin1x1
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
namespace Cut19Min1x1
open Reachability EightMin1x1
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def cut (n : Nat) : Word :=
  ⟨(List.range (6*n-3+343)).map (bit n), by
    intro h
    have t := congrArg List.length h
    simp at t⟩
theorem length_cut (n : Nat) : (cut n).turns.length = 6*n-3+343 := by simp [cut]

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
    RawEntry (cut 15) Branch1.split 217575 Branch1.frame ∧
    AlignedWalk (cut 15) Branch1.split 217575 Branch1.frame ∧
    Highway (fun j => orbit (cut 15) (217575+j)) 1132 (2,2) := by
  have a : Agrees Branch1.rule (cut 15) 267 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Branch1.origin Branch1.prefix_agrees (by decide)
    (Balance.covered Branch1.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut15

theorem cut16 :
    Primitive (cut 16) ∧
    RawEntry (cut 16) Case180x1.split 252114 Case180x1.frame ∧
    AlignedWalk (cut 16) Case180x1.split 252114 Case180x1.frame ∧
    Highway (fun j => orbit (cut 16) (252114+j)) 1212 (-2,2) := by
  have a : Agrees Case180x1.rule (cut 16) 298 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend Case180x1.origin Case180x1.prefix_agrees (by decide)
    (Balance.covered Case180x1.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut16

theorem cut17 :
    Primitive (cut 17) ∧
    RawEntry (cut 17) NextMin1.split 445811 NextMin1.frame ∧
    AlignedWalk (cut 17) NextMin1.split 445811 NextMin1.frame ∧
    Highway (fun j => orbit (cut 17) (445811+j)) 1292 (-2,-2) := by
  have a : Agrees NextMin1.rule (cut 17) 334 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend NextMin1.origin NextMin1.prefix_agrees (by decide)
    (Balance.covered NextMin1.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut17

theorem cut18 :
    Primitive (cut 18) ∧
    RawEntry (cut 18) NextMin1x1.split 356076 NextMin1x1.frame ∧
    AlignedWalk (cut 18) NextMin1x1.split 356076 NextMin1x1.frame ∧
    Highway (fun j => orbit (cut 18) (356076+j)) 1372 (-2,2) := by
  have a : Agrees NextMin1x1.rule (cut 18) 373 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend NextMin1x1.origin NextMin1x1.prefix_agrees (by decide)
    (Balance.covered NextMin1x1.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut18

theorem cut19 :
    Primitive (cut 19) ∧
    RawEntry (cut 19) NineteenMin1x1.split 571816 NineteenMin1x1.frame ∧
    AlignedWalk (cut 19) NineteenMin1x1.split 571816 NineteenMin1x1.frame ∧
    Highway (fun j => orbit (cut 19) (571816+j)) 1452 (2,-2) := by
  have a : Agrees NineteenMin1x1.rule (cut 19) 455 := CheckPrefix.sound (by decide +kernel)
  obtain ⟨e,u⟩ := Reachability.extend NineteenMin1x1.origin NineteenMin1x1.prefix_agrees (by decide)
    (Balance.covered NineteenMin1x1.bounded) a
  exact ⟨Completion.checked (by decide +kernel),
    e,Reachability.realised e.lift u,Lift.carried e.lift u⟩
#print axioms cut19
end Cut19Min1x1
