import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder237 158 0xb00c00d00000100200300400000100200000000100000000000000000100200000000100200000000100200300000000100200000000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5885
#last_grid gridOrder237 runOrder237

namespace Order237
def rule := Lift.literal 157 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 126, 127, 131, 132, 135, 136, 139, 140, 141, 142, 143, 145, 146, 149, 154]
def split : Second.Split 10 := ⟨5,5,4,2,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00d00000100200300400000100200000000100000000000000000100200000000100200000000100200300000000100200000000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 126, 127, 131, 132, 135, 136, 139, 140, 141, 142, 143, 145, 146, 149, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=157) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 126, 127, 131, 132, 135, 136, 139, 140, 141, 142, 143, 145, 146, 149, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 5885 (start 21) gridOrder237 := runOrder237

theorem grid : Lift.gate 158 13 21 frame split 42791
    (Carrier.stop 158 schedule gridOrder237) = true := by decide +kernel

theorem entered : Lift.Entry rule 42791 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,43,34⟩ 157 21 42791
    (Carrier.stop 158 schedule gridOrder237) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42791 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42791 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 123, 126, 127, 131, 132, 135, 136, 139, 140, 141, 142, 143, 145, 146, 149, 154]

theorem transferred : RawEntry witness split 42791 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42791 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42791 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42791) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42791+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42791) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42791 frame ∧
      Highway (fun i => orbit v (42791+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order237
