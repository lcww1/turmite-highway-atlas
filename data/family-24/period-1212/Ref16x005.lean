import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x005 228 0xf00000000000100000100200000100000100000100000100000100200300400500600700800000100000100000100000000100000100200300000000100200000100000000100000000000100000000100200000100000000000100200000100200300400500600000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 8933
#last_grid gridRef16x005 runRef16x005

namespace Ref16x005
def rule := Lift.literal 227 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 165, 168, 169, 170, 172, 175, 176, 178, 179, 180, 182, 183, 185, 188, 189, 193, 195, 196, 198, 200, 202, 211, 213, 215, 217, 219, 222, 224, 225, 226]
def split : Second.Split 14 := ⟨0,0,5,11,12,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000000000100000100200000100000100000100000100000100200300400500600700800000100000100000100000000100000100200300000000100200000100000000100000000000100000000100200000100000000000100200000100200300400500600000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 165, 168, 169, 170, 172, 175, 176, 178, 179, 180, 182, 183, 185, 188, 189, 193, 195, 196, 198, 200, 202, 211, 213, 215, 217, 219, 222, 224, 225, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=227) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 165, 168, 169, 170, 172, 175, 176, 178, 179, 180, 182, 183, 185, 188, 189, 193, 195, 196, 198, 200, 202, 211, 213, 215, 217, 219, 222, 224, 225, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 8933 (start 20) gridRef16x005 := runRef16x005

theorem grid : Lift.gate 228 34 20 frame split 70168
    (Carrier.stop 228 schedule gridRef16x005) = true := by decide +kernel

theorem entered : Lift.Entry rule 70168 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-20,38,46⟩ 227 20 70168
    (Carrier.stop 228 schedule gridRef16x005) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70168 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70168 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 165, 168, 169, 170, 172, 175, 176, 178, 179, 180, 182, 183, 185, 188, 189, 193, 195, 196, 198, 200, 202, 211, 213, 215, 217, 219, 222, 224, 225, 226]

theorem transferred : RawEntry witness split 70168 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70168 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70168 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=70168) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70168+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=70168) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70168 frame ∧
      Highway (fun i => orbit v (70168+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x005
