import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x721 228 0xf01000000000100000100000100000100200300400000100200300400500000100000000000100000000000100000100000100200000000000100000100000100200300400000000100200000000100000000000100000000100200300400500000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 6854
#last_grid gridRef16x721 runRef16x721

namespace Ref16x721
def rule := Lift.literal 227 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 213, 218, 220, 222, 224, 225]
def split : Second.Split 14 := ⟨3,9,1,8,3,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf01000000000100000100000100000100200300400000100200300400500000100000000000100000000000100000100000100200000000000100000100000100200300400000000100200000000100000000000100000000100200300400500000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 213, 218, 220, 222, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=227) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 213, 218, 220, 222, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 6854 (start 21) gridRef16x721 := runRef16x721

theorem grid : Lift.gate 228 17 21 frame split 74146
    (Carrier.stop 228 schedule gridRef16x721) = true := by decide +kernel

theorem entered : Lift.Entry rule 74146 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-14,43,47⟩ 227 21 74146
    (Carrier.stop 228 schedule gridRef16x721) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74146 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74146 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 169, 170, 172, 173, 174, 176, 177, 180, 181, 186, 188, 190, 191, 192, 195, 197, 199, 200, 201, 203, 204, 205, 207, 213, 218, 220, 222, 224, 225]

theorem transferred : RawEntry witness split 74146 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74146 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74146 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=74146) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74146+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=74146) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74146 frame ∧
      Highway (fun i => orbit v (74146+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x721
