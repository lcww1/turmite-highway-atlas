import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder234 203 0xb00c00d00000100000100000100200300400000000100000000000100000100000100000100000000000000000000000000000000000100200300000100200300400500600000000000000000000100200300400500000100000000100200300400000000100200300400500000000000100200300000100200300400000100200300400000100200300400500000100000000000100200300400000100000100200000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 6140
#last_grid gridOrder234 runOrder234

namespace Order234
def rule := Lift.literal 202 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179, 181, 183, 185, 186, 187, 189, 190, 195, 197, 199]
def split : Second.Split 10 := ⟨5,5,7,2,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00c00d00000100000100000100200300400000000100000000000100000100000100000100000000000000000000000000000000000100200300000100200300400500600000000000000000000100200300400500000100000000100200300400000000100200300400500000000000100200300000100200300400000100200300400000100200300400500000100000000000100200300400000100000100200000000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179, 181, 183, 185, 186, 187, 189, 190, 195, 197, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=202) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179, 181, 183, 185, 186, 187, 189, 190, 195, 197, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 6140 (start 21) gridOrder234 := runOrder234

theorem grid : Lift.gate 203 13 21 frame split 42137
    (Carrier.stop 203 schedule gridOrder234) = true := by decide +kernel

theorem entered : Lift.Entry rule 42137 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,35,36⟩ 202 21 42137
    (Carrier.stop 203 schedule gridOrder234) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42137 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42137 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 94, 97, 99, 104, 105, 106, 108, 114, 119, 124, 128, 129, 130, 136, 137, 142, 143, 145, 151, 152, 153, 154, 155, 156, 163, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 179, 181, 183, 185, 186, 187, 189, 190, 195, 197, 199]

theorem transferred : RawEntry witness split 42137 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42137 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42137 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42137) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42137+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42137) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42137 frame ∧
      Highway (fun i => orbit v (42137+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order234
