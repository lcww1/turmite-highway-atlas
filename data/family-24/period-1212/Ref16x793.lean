import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x793 211 0xf01000000000000000100200000100200000000000100200000100000000100200000000100200300400000100200300400500600000000100000000100000000000000100200300400000100200300400500000000100200300400500600000100000000000100200300400000100000000100200300400000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 31 "" 16384 18650
#last_grid gridRef16x793 runRef16x793

namespace Ref16x793
def rule := Lift.literal 210 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 135, 136, 138, 143, 144, 145, 147, 154, 155, 161, 166, 167, 168, 169, 171, 172, 174, 175, 182, 187, 188, 191, 192, 194, 197, 198, 199, 202, 205, 206, 207, 208]
def split : Second.Split 14 := ⟨4,0,13,7,12,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0xf01000000000000000100200000100200000000000100200000100000000100200000000100200300400000100200300400500600000000100000000100000000000000100200300400000100200300400500000000100200300400500600000100000000000100200300400000100000000100200300400000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 135, 136, 138, 143, 144, 145, 147, 154, 155, 161, 166, 167, 168, 169, 171, 172, 174, 175, 182, 187, 188, 191, 192, 194, 197, 198, 199, 202, 205, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 135, 136, 138, 143, 144, 145, 147, 154, 155, 161, 166, 167, 168, 169, 171, 172, 174, 175, 182, 187, 188, 191, 192, 194, 197, 198, 199, 202, 205, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 18650 (start 31) gridRef16x793 := runRef16x793

theorem grid : Lift.gate 211 17 31 frame split 147714
    (Carrier.stop 211 schedule gridRef16x793) = true := by decide +kernel

theorem entered : Lift.Entry rule 147714 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-22,63,51⟩ 210 31 147714
    (Carrier.stop 211 schedule gridRef16x793) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 147714 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 147714 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 135, 136, 138, 143, 144, 145, 147, 154, 155, 161, 166, 167, 168, 169, 171, 172, 174, 175, 182, 187, 188, 191, 192, 194, 197, 198, 199, 202, 205, 206, 207, 208]

theorem transferred : RawEntry witness split 147714 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 147714 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 147714 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=147714) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (147714+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=147714) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 147714 frame ∧
      Highway (fun i => orbit v (147714+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x793
