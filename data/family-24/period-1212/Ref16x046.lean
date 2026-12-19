import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x046 211 0xf00000000100200300400500000000000000100200000100000000100200300400000000100200300000100200000100000100000000000000100000000100200300000100000000100200300000000000100000100200300000100000000100200000100200000100000000000000100200300000000100200300400500000000000100000000000100200300400000100200300400500000100200000000000100000000100200300400000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 18 "" 16384 6978
#last_grid gridRef16x046 runRef16x046

namespace Ref16x046
def rule := Lift.literal 210 [14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 178, 180, 183, 187, 188, 193, 194, 196, 199, 200, 201, 202, 208, 209]
def split : Second.Split 14 := ⟨11,9,13,0,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-5),.east⟩
def schedule := 0xf00000000100200300400500000000000000100200000100000000100200300400000000100200300000100200000100000100000000000000100000000100200300000100000000100200300000000000100000100200300000100000000100200000100200000100000000000000100200300000000100200300400500000000000100000000000100200300400000100200300400500000100200000000000100000000100200300400000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 178, 180, 183, 187, 188, 193, 194, 196, 199, 200, 201, 202, 208, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 178, 180, 183, 187, 188, 193, 194, 196, 199, 200, 201, 202, 208, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 6978 (start 18) gridRef16x046 := runRef16x046

theorem grid : Lift.gate 211 28 18 frame split 58922
    (Carrier.stop 211 schedule gridRef16x046) = true := by decide +kernel

theorem entered : Lift.Entry rule 58922 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-21,35,34⟩ 210 18 58922
    (Carrier.stop 211 schedule gridRef16x046) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58922 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58922 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 209 [14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 178, 180, 183, 187, 188, 193, 194, 196, 199, 200, 201, 202, 208, 209]

theorem transferred : RawEntry witness split 58922 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58922 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58922 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=58922) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58922+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=58922) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58922 frame ∧
      Highway (fun i => orbit v (58922+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x046
