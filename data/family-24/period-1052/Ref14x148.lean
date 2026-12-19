import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x148 159 0xd00e00000100000100000100000100200000000000100200000000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2161
#last_grid gridRef14x148 runRef14x148

namespace Ref14x148
def rule := Lift.literal 158 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 142, 145, 146, 147, 150, 152, 154, 156]
def split : Second.Split 12 := ⟨8,10,7,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00000100000100000100000100200000000000100200000000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 159 schedule :=
  Lift.checked (k:=158) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 142, 145, 146, 147, 150, 152, 154, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=158) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 142, 145, 146, 147, 150, 152, 154, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 159 schedule 2161 (start 11) gridRef14x148 := runRef14x148

theorem grid : Lift.gate 159 13 11 frame split 19203
    (Carrier.stop 159 schedule gridRef14x148) = true := by decide +kernel

theorem entered : Lift.Entry rule 19203 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,21,24⟩ 158 11 19203
    (Carrier.stop 159 schedule gridRef14x148) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19203 ≤ 158 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19203 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 142, 145, 146, 147, 150, 152, 154, 156]

theorem transferred : RawEntry witness split 19203 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19203 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19203 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=19203) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19203+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=19203) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 158 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19203 frame ∧
      Highway (fun i => orbit v (19203+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=158) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x148
