import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x211 241 0xf00000000100000000100000100000000100000100200300400000100200000100000000000000100200300000000100200000100000000100200000100000100200300000000000000100000100200300400500600700000100000100000000100200300000000100000100000000000000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 8198
#last_grid gridRef16x211 runRef16x211

namespace Ref16x211
def rule := Lift.literal 240 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 167, 168, 170, 172, 173, 177, 178, 180, 182, 190, 192, 193, 194, 195, 199, 201, 204, 205, 207, 210, 211, 215, 216, 217, 218, 220, 223, 228, 230, 231, 233, 235, 236, 238, 239]
def split : Second.Split 14 := ⟨1,1,1,10,11,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf00000000100000000100000100000000100000100200300400000100200000100000000000000100200300000000100200000100000000100200000100000100200300000000000000100000100200300400500600700000100000100000000100200300000000100000100000000000000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 167, 168, 170, 172, 173, 177, 178, 180, 182, 190, 192, 193, 194, 195, 199, 201, 204, 205, 207, 210, 211, 215, 216, 217, 218, 220, 223, 228, 230, 231, 233, 235, 236, 238, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=240) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 167, 168, 170, 172, 173, 177, 178, 180, 182, 190, 192, 193, 194, 195, 199, 201, 204, 205, 207, 210, 211, 215, 216, 217, 218, 220, 223, 228, 230, 231, 233, 235, 236, 238, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 8198 (start 23) gridRef16x211 := runRef16x211

theorem grid : Lift.gate 241 21 23 frame split 73810
    (Carrier.stop 241 schedule gridRef16x211) = true := by decide +kernel

theorem entered : Lift.Entry rule 73810 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,45,42⟩ 240 23 73810
    (Carrier.stop 241 schedule gridRef16x211) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73810 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73810 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 166, 167, 168, 170, 172, 173, 177, 178, 180, 182, 190, 192, 193, 194, 195, 199, 201, 204, 205, 207, 210, 211, 215, 216, 217, 218, 220, 223, 228, 230, 231, 233, 235, 236, 238, 239]

theorem transferred : RawEntry witness split 73810 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73810 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73810 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73810) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73810+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73810) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73810 frame ∧
      Highway (fun i => orbit v (73810+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x211
