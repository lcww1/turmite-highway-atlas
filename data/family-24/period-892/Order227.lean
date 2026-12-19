import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder227 159 0xb00c00000000100000100000100000000000000000100200000100200000100200000100200000000000100200000000100000100000100000000000100200300400000100200000000100200300400000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 11048
#last_grid gridOrder227 runOrder227

namespace Order227
def rule := Lift.literal 158 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 123, 125, 127, 128, 131, 132, 133, 136, 139, 142, 145, 146, 147, 148, 149, 151, 153, 155, 156]
def split : Second.Split 10 := ⟨5,6,3,2,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-17),.east⟩
def schedule := 0xb00c00000000100000100000100000000000000000100200000100200000100200000100200000000000100200000000100000100000100000000000100200300400000100200000000100200300400000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 159 schedule :=
  Lift.checked (k:=158) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 123, 125, 127, 128, 131, 132, 133, 136, 139, 142, 145, 146, 147, 148, 149, 151, 153, 155, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=158) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 123, 125, 127, 128, 131, 132, 133, 136, 139, 142, 145, 146, 147, 148, 149, 151, 153, 155, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 159 schedule 11048 (start 23) gridOrder227 := runOrder227

theorem grid : Lift.gate 159 15 23 frame split 75454
    (Carrier.stop 159 schedule gridOrder227) = true := by decide +kernel

theorem entered : Lift.Entry rule 75454 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-20,48,46⟩ 158 23 75454
    (Carrier.stop 159 schedule gridOrder227) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75454 ≤ 158 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75454 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 123, 125, 127, 128, 131, 132, 133, 136, 139, 142, 145, 146, 147, 148, 149, 151, 153, 155, 156]

theorem transferred : RawEntry witness split 75454 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75454 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75454 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=75454) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75454+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=75454) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 158 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75454 frame ∧
      Highway (fun i => orbit v (75454+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=158) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order227
