import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x629 193 0xf01001100000100200000000000000100200000100000000000100000000100200000000100200000100000000000100000000100200000100000100200000100000100200300000000100200300400000100200300000100000100200300000000100200000000100200000000000100200300000100000100200000100000100200300400500600700800000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 13 "" 16384 4007
#last_grid gridRef16x629 runRef16x629

namespace Ref16x629
def rule := Lift.literal 192 [14, 30, 46, 62, 78, 93, 94, 95, 99, 108, 110, 113, 115, 119, 120, 121, 124, 125, 128, 129, 133, 135, 139, 144, 145, 149, 151, 154, 156, 159, 160, 162, 163, 164, 166, 169, 170, 173, 174, 176, 177, 178, 180, 183, 184, 185, 186, 189]
def split : Second.Split 14 := ⟨3,2,14,8,10,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf01001100000100200000000000000100200000100000000000100000000100200000000100200000100000000000100000000100200000100000100200000100000100200300000000100200300400000100200300000100000100200300000000100200000000100200000000000100200300000100000100200000100000100200300400500600700800000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 108, 110, 113, 115, 119, 120, 121, 124, 125, 128, 129, 133, 135, 139, 144, 145, 149, 151, 154, 156, 159, 160, 162, 163, 164, 166, 169, 170, 173, 174, 176, 177, 178, 180, 183, 184, 185, 186, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 108, 110, 113, 115, 119, 120, 121, 124, 125, 128, 129, 133, 135, 139, 144, 145, 149, 151, 154, 156, 159, 160, 162, 163, 164, 166, 169, 170, 173, 174, 176, 177, 178, 180, 183, 184, 185, 186, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 4007 (start 13) gridRef16x629 := runRef16x629

theorem grid : Lift.gate 193 13 13 frame split 53779
    (Carrier.stop 193 schedule gridRef16x629) = true := by decide +kernel

theorem entered : Lift.Entry rule 53779 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,37,42⟩ 192 13 53779
    (Carrier.stop 193 schedule gridRef16x629) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53779 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53779 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [14, 30, 46, 62, 78, 93, 94, 95, 99, 108, 110, 113, 115, 119, 120, 121, 124, 125, 128, 129, 133, 135, 139, 144, 145, 149, 151, 154, 156, 159, 160, 162, 163, 164, 166, 169, 170, 173, 174, 176, 177, 178, 180, 183, 184, 185, 186, 189]

theorem transferred : RawEntry witness split 53779 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53779 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53779 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=53779) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53779+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=53779) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53779 frame ∧
      Highway (fun i => orbit v (53779+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x629
