import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x111 218 0xf01000000100000100200000100000100000000000000100000100000000100200000100000100200300000100000000100200300000100200000100200300400500000000100000100200300400500600700000100200300000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 8610
#last_grid gridRef16x111 runRef16x111

namespace Ref16x111
def rule := Lift.literal 217 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 162, 170, 172, 173, 179, 182, 186, 187, 189, 193, 195, 198, 199, 201, 203, 204, 205, 206, 208, 210, 213, 215]
def split : Second.Split 14 := ⟨11,5,8,0,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf01000000100000100200000100000100000000000000100000100000000100200000100000100200300000100000000100200300000100200000100200300400500000000100000100200300400500600700000100200300000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 162, 170, 172, 173, 179, 182, 186, 187, 189, 193, 195, 198, 199, 201, 203, 204, 205, 206, 208, 210, 213, 215]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=217) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 162, 170, 172, 173, 179, 182, 186, 187, 189, 193, 195, 198, 199, 201, 203, 204, 205, 206, 208, 210, 213, 215]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 8610 (start 22) gridRef16x111 := runRef16x111

theorem grid : Lift.gate 218 34 22 frame split 77618
    (Carrier.stop 218 schedule gridRef16x111) = true := by decide +kernel

theorem entered : Lift.Entry rule 77618 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-19,41,49⟩ 217 22 77618
    (Carrier.stop 218 schedule gridRef16x111) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77618 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77618 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 215 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 162, 170, 172, 173, 179, 182, 186, 187, 189, 193, 195, 198, 199, 201, 203, 204, 205, 206, 208, 210, 213, 215]

theorem transferred : RawEntry witness split 77618 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77618 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77618 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=77618) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77618+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=77618) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77618 frame ∧
      Highway (fun i => orbit v (77618+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x111
