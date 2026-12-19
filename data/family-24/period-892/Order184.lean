import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder184 187 0xb00000000100200000000000000100000100200300000000100200000000000000100200000100000100200300000000100200300400000100200000000000000000000100000000000100200300400500000000100200300000100000100000100000000000000100200300000000000100200000100000100000000100000100200000100000000100000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 12211
#last_grid gridOrder184 runOrder184

namespace Order184
def rule := Lift.literal 186 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 96, 97, 99, 102, 104, 105, 107, 109, 112, 113, 114, 118, 119, 120, 121, 123, 125, 127, 131, 132, 138, 139, 140, 142, 143, 144, 145, 146, 147, 150, 155, 156, 160, 162, 165, 166, 167, 168, 171, 172, 176, 178, 179, 180, 181, 184, 185]
def split : Second.Split 10 := ⟨6,1,2,1,7,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0xb00000000100200000000000000100000100200300000000100200000000000000100200000100000100200300000000100200300400000100200000000000000000000100000000000100200300400500000000100200300000100000100000100000000000000100200300000000000100200000100000100000000100000100200000100000000100000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 96, 97, 99, 102, 104, 105, 107, 109, 112, 113, 114, 118, 119, 120, 121, 123, 125, 127, 131, 132, 138, 139, 140, 142, 143, 144, 145, 146, 147, 150, 155, 156, 160, 162, 165, 166, 167, 168, 171, 172, 176, 178, 179, 180, 181, 184, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=186) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 96, 97, 99, 102, 104, 105, 107, 109, 112, 113, 114, 118, 119, 120, 121, 123, 125, 127, 131, 132, 138, 139, 140, 142, 143, 144, 145, 146, 147, 150, 155, 156, 160, 162, 165, 166, 167, 168, 171, 172, 176, 178, 179, 180, 181, 184, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 12211 (start 19) gridOrder184 := runOrder184

theorem grid : Lift.gate 187 19 19 frame split 83851
    (Carrier.stop 187 schedule gridOrder184) = true := by decide +kernel

theorem entered : Lift.Entry rule 83851 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-20,54,43⟩ 186 19 83851
    (Carrier.stop 187 schedule gridOrder184) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83851 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83851 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 185 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 96, 97, 99, 102, 104, 105, 107, 109, 112, 113, 114, 118, 119, 120, 121, 123, 125, 127, 131, 132, 138, 139, 140, 142, 143, 144, 145, 146, 147, 150, 155, 156, 160, 162, 165, 166, 167, 168, 171, 172, 176, 178, 179, 180, 181, 184, 185]

theorem transferred : RawEntry witness split 83851 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83851 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83851 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=83851) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83851+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=83851) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83851 frame ∧
      Highway (fun i => orbit v (83851+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order184
