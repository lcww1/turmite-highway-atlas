import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x930 206 0xf01001101201301401501601701801901a01b01c00000100200300400500600700800900a00b00c00d00e00000000000100200300000000100000100200300400000000100200300000000100000000100200300400500600700000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 8603
#last_grid gridRef16x930 runRef16x930

namespace Ref16x930
def rule := Lift.literal 205 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 153, 154, 156, 157, 161, 162, 167, 169, 170, 174, 175, 176, 191]
def split : Second.Split 14 := ⟨4,10,0,7,2,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xf01001101201301401501601701801901a01b01c00000100200300400500600700800900a00b00c00d00e00000000000100200300000000100000100200300400000000100200300000000100000000100200300400500600700000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 153, 154, 156, 157, 161, 162, 167, 169, 170, 174, 175, 176, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=205) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 153, 154, 156, 157, 161, 162, 167, 169, 170, 174, 175, 176, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 8603 (start 23) gridRef16x930 := runRef16x930

theorem grid : Lift.gate 206 15 23 frame split 89319
    (Carrier.stop 206 schedule gridRef16x930) = true := by decide +kernel

theorem entered : Lift.Entry rule 89319 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,49,45⟩ 205 23 89319
    (Carrier.stop 206 schedule gridRef16x930) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 89319 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 89319 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 153, 154, 156, 157, 161, 162, 167, 169, 170, 174, 175, 176]

theorem transferred : RawEntry witness split 89319 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 89319 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 89319 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=89319) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (89319+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=89319) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 89319 frame ∧
      Highway (fun i => orbit v (89319+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x930
