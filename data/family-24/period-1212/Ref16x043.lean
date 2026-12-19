import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x043 167 0xf00000000100200300400500600000100200300400000000000000000000100000100000100200300000000000100200300400000000000100000100000000000100200000000100200000100200000100000100000100200300400500000100200300400000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 12 "" 16384 1733
#last_grid gridRef16x043 runRef16x043

namespace Ref16x043
def rule := Lift.literal 166 [14, 30, 46, 62, 78, 93, 94, 95, 99, 104, 110, 112, 114, 117, 120, 121, 124, 125, 126, 128, 130, 131, 132, 137, 138, 139, 143, 145, 147, 148, 149, 150, 151, 152, 157, 164, 165]
def split : Second.Split 14 := ⟨0,2,13,11,10,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-20),.east⟩
def schedule := 0xf00000000100200300400500600000100200300400000000000000000000100000100000100200300000000000100200300400000000000100000100000000000100200000000100200000100200000100000100000100200300400500000100200300400000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 104, 110, 112, 114, 117, 120, 121, 124, 125, 126, 128, 130, 131, 132, 137, 138, 139, 143, 145, 147, 148, 149, 150, 151, 152, 157, 164, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=166) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 104, 110, 112, 114, 117, 120, 121, 124, 125, 126, 128, 130, 131, 132, 137, 138, 139, 143, 145, 147, 148, 149, 150, 151, 152, 157, 164, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 1733 (start 12) gridRef16x043 := runRef16x043

theorem grid : Lift.gate 167 15 12 frame split 25792
    (Carrier.stop 167 schedule gridRef16x043) = true := by decide +kernel

theorem entered : Lift.Entry rule 25792 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-23,29,29⟩ 166 12 25792
    (Carrier.stop 167 schedule gridRef16x043) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25792 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25792 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [14, 30, 46, 62, 78, 93, 94, 95, 99, 104, 110, 112, 114, 117, 120, 121, 124, 125, 126, 128, 130, 131, 132, 137, 138, 139, 143, 145, 147, 148, 149, 150, 151, 152, 157, 164, 165]

theorem transferred : RawEntry witness split 25792 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25792 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25792 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=25792) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25792+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=25792) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25792 frame ∧
      Highway (fun i => orbit v (25792+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x043
