import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x006 244 0xf01000000100200300400000000100200300400500000000100000100200300400000000100000100000000100200300400000000100200000100200000100000000100200300400000100000100000100000000000100200300400000100200000100200300400500000000100000100200300400500600700000100200300000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 13810
#last_grid gridRef16x006 runRef16x006

namespace Ref16x006
def rule := Lift.literal 243 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 162, 170, 172, 173, 179, 182, 187, 188, 189, 191, 193, 195, 200, 201, 203, 206, 209, 210, 215, 216, 218, 220, 221, 226, 228, 229, 235, 236, 241]
def split : Second.Split 14 := ⟨11,12,8,0,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,1),.east⟩
def schedule := 0xf01000000100200300400000000100200300400500000000100000100200300400000000100000100000000100200300400000000100200000100200000100000000100200300400000100000100000100000000000100200300400000100200000100200300400500000000100000100200300400500600700000100200300000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 162, 170, 172, 173, 179, 182, 187, 188, 189, 191, 193, 195, 200, 201, 203, 206, 209, 210, 215, 216, 218, 220, 221, 226, 228, 229, 235, 236, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=243) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 162, 170, 172, 173, 179, 182, 187, 188, 189, 191, 193, 195, 200, 201, 203, 206, 209, 210, 215, 216, 218, 220, 221, 226, 228, 229, 235, 236, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 13810 (start 24) gridRef16x006 := runRef16x006

theorem grid : Lift.gate 244 37 24 frame split 104022
    (Carrier.stop 244 schedule gridRef16x006) = true := by decide +kernel

theorem entered : Lift.Entry rule 104022 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-24,43,54⟩ 243 24 104022
    (Carrier.stop 244 schedule gridRef16x006) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104022 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104022 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 162, 170, 172, 173, 179, 182, 187, 188, 189, 191, 193, 195, 200, 201, 203, 206, 209, 210, 215, 216, 218, 220, 221, 226, 228, 229, 235, 236, 241]

theorem transferred : RawEntry witness split 104022 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104022 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104022 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=104022) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104022+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=104022) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104022 frame ∧
      Highway (fun i => orbit v (104022+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x006
