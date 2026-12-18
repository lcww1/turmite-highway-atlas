import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder050 112 0xa00b00000100000000000000000000000100000000100200300000100000100200300400500600000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2415
#last_grid gridOrder050 runOrder050

namespace Order050
def rule := Lift.literal 111 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 94, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109]
def split : Second.Split 9 := ⟨0,5,0,6,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xa00b00000100000000000000000000000100000000100200300000100000100200300400500600000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 112 schedule :=
  Lift.checked (k:=111) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 94, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=111) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 94, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 112 schedule 2415 (start 13) gridOrder050 := runOrder050

theorem grid : Lift.gate 112 13 13 frame split 22591
    (Carrier.stop 112 schedule gridOrder050) = true := by decide +kernel

theorem entered : Lift.Entry rule 22591 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,24,37⟩ 111 13 22591
    (Carrier.stop 112 schedule gridOrder050) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22591 ≤ 111 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22591 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 109 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 94, 98, 99, 101, 102, 103, 104, 105, 106, 107, 109]

theorem transferred : RawEntry witness split 22591 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22591 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22591 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22591) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22591+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22591) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 111 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22591 frame ∧
      Highway (fun i => orbit v (22591+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=111) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order050
