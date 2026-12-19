import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder278 202 0xb00000100000000100200300000100200300400000100000000000000000000100000100000000000000000000000000000000000100200300000100200300400500600000000000000000000100200300400500000100000000100200300400000000100200300400500000000000100200300000100200300400000100200300400000100200300400500000100000000000100200300400000100000100200000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5800
#last_grid gridOrder278 runOrder278

namespace Order278
def rule := Lift.literal 201 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179, 181, 182, 183, 184, 185, 186, 188, 193, 197, 198, 200]
def split : Second.Split 10 := ⟨5,1,7,2,7,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00000100000000100200300000100200300400000100000000000000000000100000100000000000000000000000000000000000100200300000100200300400500600000000000000000000100200300400500000100000000100200300400000000100200300400500000000000100200300000100200300400000100200300400000100200300400500000100000000000100200300400000100000100200000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179, 181, 182, 183, 184, 185, 186, 188, 193, 197, 198, 200]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=201) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179, 181, 182, 183, 184, 185, 186, 188, 193, 197, 198, 200]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 5800 (start 21) gridOrder278 := runOrder278

theorem grid : Lift.gate 202 13 21 frame split 39997
    (Carrier.stop 202 schedule gridOrder278) = true := by decide +kernel

theorem entered : Lift.Entry rule 39997 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,34,36⟩ 201 21 39997
    (Carrier.stop 202 schedule gridOrder278) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39997 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39997 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 200 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179, 181, 182, 183, 184, 185, 186, 188, 193, 197, 198, 200]

theorem transferred : RawEntry witness split 39997 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39997 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39997 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39997) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39997+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39997) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 201 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39997 frame ∧
      Highway (fun i => orbit v (39997+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=201) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order278
