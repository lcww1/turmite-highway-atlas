import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x129 247 0xf01001100000100000100200000100000100200300400000000000000000100000100000100000000000000100200000100200300000100200000100000100200300400000000100200300400000000100000100000100200300400500600700800900a00000100000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 18240
#last_grid gridRef16x129 runRef16x129

namespace Ref16x129
def rule := Lift.literal 246 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 227, 228, 229, 230, 231, 236, 238, 241, 243]
def split : Second.Split 14 := ⟨0,8,9,11,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,1),.east⟩
def schedule := 0xf01001100000100000100200000100000100200300400000000000000000100000100000100000000000000100200000100200300000100200000100000100200300400000000100200300400000000100000100000100200300400500600700800900a00000100000000100200000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 247 schedule :=
  Lift.checked (k:=246) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 227, 228, 229, 230, 231, 236, 238, 241, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=246) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 227, 228, 229, 230, 231, 236, 238, 241, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 247 schedule 18240 (start 24) gridRef16x129 := runRef16x129

theorem grid : Lift.gate 247 37 24 frame split 124762
    (Carrier.stop 247 schedule gridRef16x129) = true := by decide +kernel

theorem entered : Lift.Entry rule 124762 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-24,50,53⟩ 246 24 124762
    (Carrier.stop 247 schedule gridRef16x129) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 124762 ≤ 246 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 124762 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 176, 177, 179, 190, 192, 194, 195, 200, 201, 206, 208, 211, 215, 218, 219, 220, 221, 223, 225, 227, 228, 229, 230, 231, 236, 238, 241, 243]

theorem transferred : RawEntry witness split 124762 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 124762 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 124762 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=124762) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (124762+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=124762) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 246 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 124762 frame ∧
      Highway (fun i => orbit v (124762+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=246) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x129
