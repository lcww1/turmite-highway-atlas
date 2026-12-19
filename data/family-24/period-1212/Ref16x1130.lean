import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1130 230 0xf00000100000000100000000000100200000100000000000100000100000000000000100200300400000000000100200300400000000100000000100000100000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 16 "" 16384 7595
#last_grid gridRef16x1130 runRef16x1130

namespace Ref16x1130
def rule := Lift.literal 229 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 200, 201, 202, 207, 208, 209, 210, 212, 214, 215, 216, 218, 221, 222, 223, 225, 226, 228]
def split : Second.Split 14 := ⟨5,10,5,6,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,0),.east⟩
def schedule := 0xf00000100000000100000000000100200000100000000000100000100000000000000100200300400000000000100200300400000000100000000100000100000100000100000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 200, 201, 202, 207, 208, 209, 210, 212, 214, 215, 216, 218, 221, 222, 223, 225, 226, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=229) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 200, 201, 202, 207, 208, 209, 210, 212, 214, 215, 216, 218, 221, 222, 223, 225, 226, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 7595 (start 16) gridRef16x1130 := runRef16x1130

theorem grid : Lift.gate 230 28 16 frame split 66856
    (Carrier.stop 230 schedule gridRef16x1130) = true := by decide +kernel

theorem entered : Lift.Entry rule 66856 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-16,38,43⟩ 229 16 66856
    (Carrier.stop 230 schedule gridRef16x1130) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66856 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66856 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 185, 187, 189, 191, 192, 194, 195, 200, 201, 202, 207, 208, 209, 210, 212, 214, 215, 216, 218, 221, 222, 223, 225, 226, 228]

theorem transferred : RawEntry witness split 66856 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66856 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66856 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=66856) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66856+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=66856) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66856 frame ∧
      Highway (fun i => orbit v (66856+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1130
