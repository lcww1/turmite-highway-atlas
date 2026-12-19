import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x529 236 0xd00e00f00000000100000100000000000000100200300400500600700800900a00000000100200300000000000000100200300000100000100000100200000100200000000000100000000000100000100000000000100000100000000000000100200000000100000000000100000000000000100000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 11672
#last_grid gridRef14x529 runRef14x529

namespace Ref14x529
def rule := Lift.literal 235 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 194, 197, 199, 201, 205, 206, 207, 208, 212, 213, 224, 225, 226, 227, 229, 231, 232]
def split : Second.Split 12 := ⟨3,7,9,6,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00e00f00000000100000100000000000000100200300400500600700800900a00000000100200300000000000000100200300000100000100000100200000100200000000000100000000000100000100000000000100000100000000000000100200000000100000000000100000000000000100000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 194, 197, 199, 201, 205, 206, 207, 208, 212, 213, 224, 225, 226, 227, 229, 231, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=235) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 194, 197, 199, 201, 205, 206, 207, 208, 212, 213, 224, 225, 226, 227, 229, 231, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 11672 (start 17) gridRef14x529 := runRef14x529

theorem grid : Lift.gate 236 19 17 frame split 84005
    (Carrier.stop 236 schedule gridRef14x529) = true := by decide +kernel

theorem entered : Lift.Entry rule 84005 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-27,49,49⟩ 235 17 84005
    (Carrier.stop 236 schedule gridRef14x529) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84005 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84005 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 194, 197, 199, 201, 205, 206, 207, 208, 212, 213, 224, 225, 226, 227, 229, 231, 232]

theorem transferred : RawEntry witness split 84005 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84005 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84005 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=84005) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84005+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=84005) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84005 frame ∧
      Highway (fun i => orbit v (84005+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x529
