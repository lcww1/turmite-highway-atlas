import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x389 190 0xf01000000000000100000000100200300400000000100200000000000100000100000100000100000100000100200000100200300400500600700800900000000000100200000100000100000100200300000100200000000000000000000000000000000000000000000100200000000100200300000000100200300400500000100000000100200300400500600700000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 5709
#last_grid gridRef16x389 runRef16x389

namespace Ref16x389
def rule := Lift.literal 189 [14, 30, 46, 62, 78, 93, 101, 102, 104, 110, 111, 115, 116, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 135, 139, 141, 143, 146, 147, 148, 158, 161, 163, 165, 167, 169, 171, 172, 173, 176, 177, 182, 183, 185, 186, 187]
def split : Second.Split 14 := ⟨1,12,14,10,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf01000000000000100000000100200300400000000100200000000000100000100000100000100000100000100200000100200300400500600700800900000000000100200000100000100000100200300000100200000000000000000000000000000000000000000000100200000000100200300000000100200300400500000100000000100200300400500600700000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[14, 30, 46, 62, 78, 93, 101, 102, 104, 110, 111, 115, 116, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 135, 139, 141, 143, 146, 147, 148, 158, 161, 163, 165, 167, 169, 171, 172, 173, 176, 177, 182, 183, 185, 186, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=189) (rs:=[14, 30, 46, 62, 78, 93, 101, 102, 104, 110, 111, 115, 116, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 135, 139, 141, 143, 146, 147, 148, 158, 161, 163, 165, 167, 169, 171, 172, 173, 176, 177, 182, 183, 185, 186, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 5709 (start 21) gridRef16x389 := runRef16x389

theorem grid : Lift.gate 190 13 21 frame split 64687
    (Carrier.stop 190 schedule gridRef16x389) = true := by decide +kernel

theorem entered : Lift.Entry rule 64687 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,39,43⟩ 189 21 64687
    (Carrier.stop 190 schedule gridRef16x389) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64687 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64687 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [14, 30, 46, 62, 78, 93, 101, 102, 104, 110, 111, 115, 116, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 135, 139, 141, 143, 146, 147, 148, 158, 161, 163, 165, 167, 169, 171, 172, 173, 176, 177, 182, 183, 185, 186, 187]

theorem transferred : RawEntry witness split 64687 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64687 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64687 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=64687) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64687+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=64687) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64687 frame ∧
      Highway (fun i => orbit v (64687+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x389
