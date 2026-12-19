import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x778 207 0xf00000000000000100200000100000100200000100200000000000100200000000100000000000000000100200000100000000100000100000000000000100000000100000000100200300000000000100200000000000000100200300400000100000100000000100200300000000000000000000100000100000000000100000100000100200000000100000100200000100000100000000100000000100200000000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 18 "" 16384 10652
#last_grid gridRef16x778 runRef16x778

namespace Ref16x778
def rule := Lift.literal 206 [14, 30, 46, 62, 78, 93, 94, 97, 98, 99, 102, 103, 105, 106, 108, 110, 113, 115, 116, 119, 121, 123, 124, 125, 127, 129, 130, 131, 132, 133, 134, 138, 139, 141, 143, 148, 149, 150, 151, 154, 155, 156, 160, 161, 163, 164, 166, 167, 168, 169, 171, 173, 174, 176, 179, 180, 181, 182, 183, 185, 186, 189, 190, 191, 194, 197, 199, 202, 203, 204, 205]
def split : Second.Split 14 := ⟨8,0,1,3,12,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-13),.east⟩
def schedule := 0xf00000000000000100200000100000100200000100200000000000100200000000100000000000000000100200000100000000100000100000000000000100000000100000000100200300000000000100200000000000000100200300400000100000100000000100200300000000000000000000100000100000000000100000100000100200000000100000100200000100000100000000100000000100200000000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 99, 102, 103, 105, 106, 108, 110, 113, 115, 116, 119, 121, 123, 124, 125, 127, 129, 130, 131, 132, 133, 134, 138, 139, 141, 143, 148, 149, 150, 151, 154, 155, 156, 160, 161, 163, 164, 166, 167, 168, 169, 171, 173, 174, 176, 179, 180, 181, 182, 183, 185, 186, 189, 190, 191, 194, 197, 199, 202, 203, 204, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=206) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 99, 102, 103, 105, 106, 108, 110, 113, 115, 116, 119, 121, 123, 124, 125, 127, 129, 130, 131, 132, 133, 134, 138, 139, 141, 143, 148, 149, 150, 151, 154, 155, 156, 160, 161, 163, 164, 166, 167, 168, 169, 171, 173, 174, 176, 179, 180, 181, 182, 183, 185, 186, 189, 190, 191, 194, 197, 199, 202, 203, 204, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 10652 (start 18) gridRef16x778 := runRef16x778

theorem grid : Lift.gate 207 15 18 frame split 79602
    (Carrier.stop 207 schedule gridRef16x778) = true := by decide +kernel

theorem entered : Lift.Entry rule 79602 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-16,35,42⟩ 206 18 79602
    (Carrier.stop 207 schedule gridRef16x778) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79602 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79602 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [14, 30, 46, 62, 78, 93, 94, 97, 98, 99, 102, 103, 105, 106, 108, 110, 113, 115, 116, 119, 121, 123, 124, 125, 127, 129, 130, 131, 132, 133, 134, 138, 139, 141, 143, 148, 149, 150, 151, 154, 155, 156, 160, 161, 163, 164, 166, 167, 168, 169, 171, 173, 174, 176, 179, 180, 181, 182, 183, 185, 186, 189, 190, 191, 194, 197, 199, 202, 203, 204, 205]

theorem transferred : RawEntry witness split 79602 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79602 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79602 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=79602) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79602+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=79602) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79602 frame ∧
      Highway (fun i => orbit v (79602+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x778
