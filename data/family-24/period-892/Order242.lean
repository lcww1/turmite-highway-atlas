import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder242 129 0xb00000100000000100200300400000100000000100000000100000100200000000100200300000100200300400500600700800900000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1441
#last_grid gridOrder242 runOrder242

namespace Order242
def rule := Lift.literal 128 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 103, 107, 108, 111, 113, 114, 116, 117, 119, 124, 125, 127]
def split : Second.Split 10 := ⟨5,4,10,2,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000100000000100200300400000100000000100000000100000100200000000100200300000100200300400500600700800900000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 129 schedule :=
  Lift.checked (k:=128) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 103, 107, 108, 111, 113, 114, 116, 117, 119, 124, 125, 127]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=128) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 103, 107, 108, 111, 113, 114, 116, 117, 119, 124, 125, 127]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 129 schedule 1441 (start 11) gridOrder242 := runOrder242

theorem grid : Lift.gate 129 13 11 frame split 14639
    (Carrier.stop 129 schedule gridOrder242) = true := by decide +kernel

theorem entered : Lift.Entry rule 14639 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,24⟩ 128 11 14639
    (Carrier.stop 129 schedule gridOrder242) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14639 ≤ 128 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14639 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 127 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 103, 107, 108, 111, 113, 114, 116, 117, 119, 124, 125, 127]

theorem transferred : RawEntry witness split 14639 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14639 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14639 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14639) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14639+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14639) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 128 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14639 frame ∧
      Highway (fun i => orbit v (14639+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=128) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order242
