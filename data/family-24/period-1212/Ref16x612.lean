import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x612 212 0xf01000000100000100200300000000000100000000100200300400000100200000000000000000000000000100200000100000100000000000000100200000000000000100000000100200000000100000100200000100200300000000100200300400500000000100200000000100200300000100000100000000000100200000100000100000000000000000100200000000100000000000000100000000000100000000100000100000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 15107
#last_grid gridRef16x612 runRef16x612

namespace Ref16x612
def rule := Lift.literal 211 [14, 30, 46, 62, 78, 96, 97, 98, 100, 102, 103, 105, 106, 107, 109, 110, 111, 112, 114, 115, 118, 119, 120, 121, 122, 124, 126, 129, 130, 131, 133, 135, 139, 140, 143, 144, 150, 151, 155, 158, 160, 161, 164, 165, 167, 168, 169, 170, 173, 174, 175, 176, 178, 180, 183, 184, 185, 186, 187, 188, 189, 190, 193, 198, 199, 201, 202, 203, 207, 209]
def split : Second.Split 14 := ⟨3,1,12,8,11,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,33),.west⟩
def schedule := 0xf01000000100000100200300000000000100000000100200300400000100200000000000000000000000000100200000100000100000000000000100200000000000000100000000100200000000100000100200000100200300000000100200300400500000000100200000000100200300000100000100000000000100200000100000100000000000000000100200000000100000000000000100000000000100000000100000100000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[14, 30, 46, 62, 78, 96, 97, 98, 100, 102, 103, 105, 106, 107, 109, 110, 111, 112, 114, 115, 118, 119, 120, 121, 122, 124, 126, 129, 130, 131, 133, 135, 139, 140, 143, 144, 150, 151, 155, 158, 160, 161, 164, 165, 167, 168, 169, 170, 173, 174, 175, 176, 178, 180, 183, 184, 185, 186, 187, 188, 189, 190, 193, 198, 199, 201, 202, 203, 207, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=211) (rs:=[14, 30, 46, 62, 78, 96, 97, 98, 100, 102, 103, 105, 106, 107, 109, 110, 111, 112, 114, 115, 118, 119, 120, 121, 122, 124, 126, 129, 130, 131, 133, 135, 139, 140, 143, 144, 150, 151, 155, 158, 160, 161, 164, 165, 167, 168, 169, 170, 173, 174, 175, 176, 178, 180, 183, 184, 185, 186, 187, 188, 189, 190, 193, 198, 199, 201, 202, 203, 207, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 15107 (start 25) gridRef16x612 := runRef16x612

theorem grid : Lift.gate 212 15 25 frame split 112810
    (Carrier.stop 212 schedule gridRef16x612) = true := by decide +kernel

theorem entered : Lift.Entry rule 112810 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-17,41,54⟩ 211 25 112810
    (Carrier.stop 212 schedule gridRef16x612) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 112810 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 112810 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 209 [14, 30, 46, 62, 78, 96, 97, 98, 100, 102, 103, 105, 106, 107, 109, 110, 111, 112, 114, 115, 118, 119, 120, 121, 122, 124, 126, 129, 130, 131, 133, 135, 139, 140, 143, 144, 150, 151, 155, 158, 160, 161, 164, 165, 167, 168, 169, 170, 173, 174, 175, 176, 178, 180, 183, 184, 185, 186, 187, 188, 189, 190, 193, 198, 199, 201, 202, 203, 207, 209]

theorem transferred : RawEntry witness split 112810 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 112810 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 112810 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=112810) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (112810+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=112810) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 211 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 112810 frame ∧
      Highway (fun i => orbit v (112810+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=211) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x612
