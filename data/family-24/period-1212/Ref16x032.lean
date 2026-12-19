import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x032 215 0xf00000100200300000000100000000100000000100000100200000000100200000100000000000100000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 29 "" 16384 10951
#last_grid gridRef16x032 runRef16x032

namespace Ref16x032
def rule := Lift.literal 214 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 196, 197, 200, 202, 203, 205, 206, 208, 209, 213]
def split : Second.Split 14 := ⟨0,2,2,11,10,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,19),.west⟩
def schedule := 0xf00000100200300000000100000000100000000100000100200000000100200000100000000000100000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 196, 197, 200, 202, 203, 205, 206, 208, 209, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=214) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 196, 197, 200, 202, 203, 205, 206, 208, 209, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 10951 (start 29) gridRef16x032 := runRef16x032

theorem grid : Lift.gate 215 17 29 frame split 98070
    (Carrier.stop 215 schedule gridRef16x032) = true := by decide +kernel

theorem entered : Lift.Entry rule 98070 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-14,49,39⟩ 214 29 98070
    (Carrier.stop 215 schedule gridRef16x032) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98070 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98070 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 196, 197, 200, 202, 203, 205, 206, 208, 209, 213]

theorem transferred : RawEntry witness split 98070 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98070 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98070 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=98070) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98070+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=98070) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98070 frame ∧
      Highway (fun i => orbit v (98070+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x032
