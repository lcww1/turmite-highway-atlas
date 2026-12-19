import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x164 165 0xf01000000100000100200000100200000100200000100000000000100000100000100200000000100000100000100200000000100200300000100200300000100200300000000000100000100000000100200000100200000000000100200300000100000100200300400000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 29 "" 16384 5156
#last_grid gridRef16x164 runRef16x164

namespace Ref16x164
def rule := Lift.literal 164 [14, 30, 46, 62, 78, 93, 98, 100, 104, 105, 106, 109, 112, 113, 115, 117, 118, 119, 123, 127, 131, 132, 135, 137, 139, 140, 143, 145, 147, 148, 149, 151, 154, 157, 160, 162]
def split : Second.Split 14 := ⟨0,10,14,11,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,0),.south⟩
def schedule := 0xf01000000100000100200000100200000100200000100000000000100000100000100200000000100000100000100200000000100200300000100200300000100200300000000000100000100000000100200000100200000000000100200300000100000100200300400000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[14, 30, 46, 62, 78, 93, 98, 100, 104, 105, 106, 109, 112, 113, 115, 117, 118, 119, 123, 127, 131, 132, 135, 137, 139, 140, 143, 145, 147, 148, 149, 151, 154, 157, 160, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=164) (rs:=[14, 30, 46, 62, 78, 93, 98, 100, 104, 105, 106, 109, 112, 113, 115, 117, 118, 119, 123, 127, 131, 132, 135, 137, 139, 140, 143, 145, 147, 148, 149, 151, 154, 157, 160, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 5156 (start 29) gridRef16x164 := runRef16x164

theorem grid : Lift.gate 165 30 29 frame split 70617
    (Carrier.stop 165 schedule gridRef16x164) = true := by decide +kernel

theorem entered : Lift.Entry rule 70617 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-18,44,46⟩ 164 29 70617
    (Carrier.stop 165 schedule gridRef16x164) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70617 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70617 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [14, 30, 46, 62, 78, 93, 98, 100, 104, 105, 106, 109, 112, 113, 115, 117, 118, 119, 123, 127, 131, 132, 135, 137, 139, 140, 143, 145, 147, 148, 149, 151, 154, 157, 160, 162]

theorem transferred : RawEntry witness split 70617 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70617 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70617 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=70617) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70617+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=70617) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70617 frame ∧
      Highway (fun i => orbit v (70617+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x164
