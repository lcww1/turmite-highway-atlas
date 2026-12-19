import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x777 228 0xf01000000000100200300000100000000000100000000000000100200300400500000100000000000100000000100200000000000100000100000100000100000000100000100200000100200300000100000100000100000000000000000100200000100200300400000000000000000000100000100000100200000100000000000000100200000000100200000100000100000000000000100200300400500000000100000000000100000100000100000000000000100000100200300400500600700000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 31 "" 16384 6125
#last_grid gridRef16x777 runRef16x777

namespace Ref16x777
def rule := Lift.literal 227 [14, 30, 46, 62, 78, 93, 96, 104, 106, 107, 108, 109, 111, 113, 115, 116, 117, 119, 120, 126, 127, 128, 129, 131, 133, 136, 137, 140, 141, 142, 143, 145, 148, 150, 152, 153, 154, 155, 156, 157, 162, 165, 166, 167, 168, 169, 171, 173, 175, 179, 182, 184, 185, 187, 189, 191, 193, 194, 195, 198, 199, 201, 202, 203, 205, 211, 212, 213, 214, 216, 217, 218, 220, 224, 225]
def split : Second.Split 14 := ⟨8,0,2,3,12,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,-17),.south⟩
def schedule := 0xf01000000000100200300000100000000000100000000000000100200300400500000100000000000100000000100200000000000100000100000100000100000000100000100200000100200300000100000100000100000000000000000100200000100200300400000000000000000000100000100000100200000100000000000000100200000000100200000100000100000000000000100200300400500000000100000000000100000100000100000000000000100000100200300400500600700000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[14, 30, 46, 62, 78, 93, 96, 104, 106, 107, 108, 109, 111, 113, 115, 116, 117, 119, 120, 126, 127, 128, 129, 131, 133, 136, 137, 140, 141, 142, 143, 145, 148, 150, 152, 153, 154, 155, 156, 157, 162, 165, 166, 167, 168, 169, 171, 173, 175, 179, 182, 184, 185, 187, 189, 191, 193, 194, 195, 198, 199, 201, 202, 203, 205, 211, 212, 213, 214, 216, 217, 218, 220, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=227) (rs:=[14, 30, 46, 62, 78, 93, 96, 104, 106, 107, 108, 109, 111, 113, 115, 116, 117, 119, 120, 126, 127, 128, 129, 131, 133, 136, 137, 140, 141, 142, 143, 145, 148, 150, 152, 153, 154, 155, 156, 157, 162, 165, 166, 167, 168, 169, 171, 173, 175, 179, 182, 184, 185, 187, 189, 191, 193, 194, 195, 198, 199, 201, 202, 203, 205, 211, 212, 213, 214, 216, 217, 218, 220, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 6125 (start 31) gridRef16x777 := runRef16x777

theorem grid : Lift.gate 228 13 31 frame split 61031
    (Carrier.stop 228 schedule gridRef16x777) = true := by decide +kernel

theorem entered : Lift.Entry rule 61031 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-18,41,38⟩ 227 31 61031
    (Carrier.stop 228 schedule gridRef16x777) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61031 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61031 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [14, 30, 46, 62, 78, 93, 96, 104, 106, 107, 108, 109, 111, 113, 115, 116, 117, 119, 120, 126, 127, 128, 129, 131, 133, 136, 137, 140, 141, 142, 143, 145, 148, 150, 152, 153, 154, 155, 156, 157, 162, 165, 166, 167, 168, 169, 171, 173, 175, 179, 182, 184, 185, 187, 189, 191, 193, 194, 195, 198, 199, 201, 202, 203, 205, 211, 212, 213, 214, 216, 217, 218, 220, 224, 225]

theorem transferred : RawEntry witness split 61031 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61031 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61031 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=61031) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61031+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=61031) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61031 frame ∧
      Highway (fun i => orbit v (61031+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x777
