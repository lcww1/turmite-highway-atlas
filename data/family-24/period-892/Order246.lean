import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder246 162 0xb00000000100200300000000000000000000000000100000000000000100200000000000100000000100000100200000100000000000100200000000000000000000000000100000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 4699
#last_grid gridOrder246 runOrder246

namespace Order246
def rule := Lift.literal 161 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 138, 139, 140, 143, 144, 145, 146, 148, 149, 150, 151, 152, 153, 154, 155, 159, 160]
def split : Second.Split 10 := ⟨2,4,4,5,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000000100200300000000000000000000000000100000000000000100200000000000100000000100000100200000100000000000100200000000000000000000000000100000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 138, 139, 140, 143, 144, 145, 146, 148, 149, 150, 151, 152, 153, 154, 155, 159, 160]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=161) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 138, 139, 140, 143, 144, 145, 146, 148, 149, 150, 151, 152, 153, 154, 155, 159, 160]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 4699 (start 21) gridOrder246 := runOrder246

theorem grid : Lift.gate 162 14 21 frame split 36603
    (Carrier.stop 162 schedule gridOrder246) = true := by decide +kernel

theorem entered : Lift.Entry rule 36603 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,34,37⟩ 161 21 36603
    (Carrier.stop 162 schedule gridOrder246) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36603 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36603 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 160 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 138, 139, 140, 143, 144, 145, 146, 148, 149, 150, 151, 152, 153, 154, 155, 159, 160]

theorem transferred : RawEntry witness split 36603 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36603 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36603 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36603) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36603+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36603) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36603 frame ∧
      Highway (fun i => orbit v (36603+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order246
