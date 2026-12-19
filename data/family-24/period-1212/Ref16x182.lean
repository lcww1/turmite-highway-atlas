import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x182 203 0xf00000100000100000000000100000100200000100200300000100000000100200300000100200300000000000000100200000100000100000000000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 7242
#last_grid gridRef16x182 runRef16x182

namespace Ref16x182
def rule := Lift.literal 202 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 165, 167, 169, 172, 173, 174, 175, 179, 183, 184, 186, 190, 193, 195, 196, 197, 199, 201]
def split : Second.Split 14 := ⟨11,0,12,0,12,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf00000100000100000000000100000100200000100200300000100000000100200300000100200300000000000000100200000100000100000000000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 165, 167, 169, 172, 173, 174, 175, 179, 183, 184, 186, 190, 193, 195, 196, 197, 199, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=202) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 165, 167, 169, 172, 173, 174, 175, 179, 183, 184, 186, 190, 193, 195, 196, 197, 199, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 7242 (start 21) gridRef16x182 := runRef16x182

theorem grid : Lift.gate 203 36 21 frame split 65078
    (Carrier.stop 203 schedule gridRef16x182) = true := by decide +kernel

theorem entered : Lift.Entry rule 65078 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,38,43⟩ 202 21 65078
    (Carrier.stop 203 schedule gridRef16x182) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65078 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65078 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 165, 167, 169, 172, 173, 174, 175, 179, 183, 184, 186, 190, 193, 195, 196, 197, 199, 201]

theorem transferred : RawEntry witness split 65078 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65078 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65078 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=65078) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65078+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=65078) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65078 frame ∧
      Highway (fun i => orbit v (65078+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x182
