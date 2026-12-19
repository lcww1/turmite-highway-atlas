import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x779 157 0xf00000000000100000100200300400000000000100000100000000000000000000000000100200300000000100200000000100200000000000100200300000100000100200000100000100200300400500600700800000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 12 "" 16384 1843
#last_grid gridRef16x779 runRef16x779

namespace Ref16x779
def rule := Lift.literal 156 [14, 30, 46, 62, 78, 93, 94, 95, 99, 108, 110, 113, 115, 119, 120, 121, 124, 125, 128, 129, 133, 134, 135, 136, 137, 138, 139, 140, 142, 144, 145, 146, 151, 153, 154, 155]
def split : Second.Split 14 := ⟨3,12,14,8,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf00000000000100000100200300400000000000100000100000000000000000000000000100200300000000100200000000100200000000000100200300000100000100200000100000100200300400500600700800000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 108, 110, 113, 115, 119, 120, 121, 124, 125, 128, 129, 133, 134, 135, 136, 137, 138, 139, 140, 142, 144, 145, 146, 151, 153, 154, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=156) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 108, 110, 113, 115, 119, 120, 121, 124, 125, 128, 129, 133, 134, 135, 136, 137, 138, 139, 140, 142, 144, 145, 146, 151, 153, 154, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 1843 (start 12) gridRef16x779 := runRef16x779

theorem grid : Lift.gate 157 13 12 frame split 28515
    (Carrier.stop 157 schedule gridRef16x779) = true := by decide +kernel

theorem entered : Lift.Entry rule 28515 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,29,30⟩ 156 12 28515
    (Carrier.stop 157 schedule gridRef16x779) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28515 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28515 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [14, 30, 46, 62, 78, 93, 94, 95, 99, 108, 110, 113, 115, 119, 120, 121, 124, 125, 128, 129, 133, 134, 135, 136, 137, 138, 139, 140, 142, 144, 145, 146, 151, 153, 154, 155]

theorem transferred : RawEntry witness split 28515 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28515 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28515 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=28515) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28515+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=28515) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28515 frame ∧
      Highway (fun i => orbit v (28515+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x779
