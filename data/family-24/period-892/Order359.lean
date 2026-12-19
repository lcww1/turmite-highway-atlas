import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder359 182 0xb00000000000100200300400500600700800000000000100000000000100000000000000000100200000100000100000000000100000100000000100200300000000000000100200300000100200000100200300400000000100200000000000000000000100200300000000100200000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 9118
#last_grid gridOrder359 runOrder359

namespace Order359
def rule := Lift.literal 181 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 129, 132, 136, 137, 138, 139, 143, 144, 146, 148, 149, 150, 152, 154, 157, 158, 159, 160, 161, 163, 164, 165, 167, 168, 169, 178, 179, 180]
def split : Second.Split 10 := ⟨3,5,7,4,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xb00000000000100200300400500600700800000000000100000000000100000000000000000100200000100000100000000000100000100000000100200300000000000000100200300000100200000100200300400000000100200000000000000000000100200300000000100200000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 129, 132, 136, 137, 138, 139, 143, 144, 146, 148, 149, 150, 152, 154, 157, 158, 159, 160, 161, 163, 164, 165, 167, 168, 169, 178, 179, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=181) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 129, 132, 136, 137, 138, 139, 143, 144, 146, 148, 149, 150, 152, 154, 157, 158, 159, 160, 161, 163, 164, 165, 167, 168, 169, 178, 179, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 9118 (start 21) gridOrder359 := runOrder359

theorem grid : Lift.gate 182 13 21 frame split 57345
    (Carrier.stop 182 schedule gridOrder359) = true := by decide +kernel

theorem entered : Lift.Entry rule 57345 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,37,41⟩ 181 21 57345
    (Carrier.stop 182 schedule gridOrder359) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57345 ≤ 181 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57345 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 129, 132, 136, 137, 138, 139, 143, 144, 146, 148, 149, 150, 152, 154, 157, 158, 159, 160, 161, 163, 164, 165, 167, 168, 169, 178, 179, 180]

theorem transferred : RawEntry witness split 57345 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57345 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57345 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=57345) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57345+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=57345) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 181 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57345 frame ∧
      Highway (fun i => orbit v (57345+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=181) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order359
