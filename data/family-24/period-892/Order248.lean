import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder248 160 0xb00c00000100000000000000100000000100200000000100200300400000000000100000000100000100200000100000000000100200000000000000000000000000100000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5713
#last_grid gridOrder248 runOrder248

namespace Order248
def rule := Lift.literal 159 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 138, 139, 140, 145, 146, 149, 150, 152, 153, 154, 155, 157]
def split : Second.Split 10 := ⟨5,4,4,2,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00000100000000000000100000000100200000000100200300400000000000100000000100000100200000100000000000100200000000000000000000000000100000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 138, 139, 140, 145, 146, 149, 150, 152, 153, 154, 155, 157]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=159) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 138, 139, 140, 145, 146, 149, 150, 152, 153, 154, 155, 157]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 5713 (start 21) gridOrder248 := runOrder248

theorem grid : Lift.gate 160 14 21 frame split 44123
    (Carrier.stop 160 schedule gridOrder248) = true := by decide +kernel

theorem entered : Lift.Entry rule 44123 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,38,40⟩ 159 21 44123
    (Carrier.stop 160 schedule gridOrder248) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44123 ≤ 159 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44123 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 157 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 126, 127, 128, 130, 133, 135, 136, 138, 139, 140, 145, 146, 149, 150, 152, 153, 154, 155, 157]

theorem transferred : RawEntry witness split 44123 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44123 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44123 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44123) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44123+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44123) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 159 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44123 frame ∧
      Highway (fun i => orbit v (44123+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=159) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order248
