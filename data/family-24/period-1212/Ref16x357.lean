import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x357 217 0xf00000100000100000100000000100200300400500000000000100200300400000000100200000000000100000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 30 "" 16384 15219
#last_grid gridRef16x357 runRef16x357

namespace Ref16x357
def rule := Lift.literal 216 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 194, 195, 200, 201, 202, 208, 209, 211, 213, 215]
def split : Second.Split 14 := ⟨10,2,2,1,10,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,19),.west⟩
def schedule := 0xf00000100000100000100000000100200300400500000000000100200300400000000100200000000000100000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 194, 195, 200, 201, 202, 208, 209, 211, 213, 215]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=216) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 194, 195, 200, 201, 202, 208, 209, 211, 213, 215]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 15219 (start 30) gridRef16x357 := runRef16x357

theorem grid : Lift.gate 217 19 30 frame split 119510
    (Carrier.stop 217 schedule gridRef16x357) = true := by decide +kernel

theorem entered : Lift.Entry rule 119510 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-14,54,41⟩ 216 30 119510
    (Carrier.stop 217 schedule gridRef16x357) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 119510 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 119510 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 215 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 194, 195, 200, 201, 202, 208, 209, 211, 213, 215]

theorem transferred : RawEntry witness split 119510 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 119510 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 119510 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=119510) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (119510+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=119510) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 119510 frame ∧
      Highway (fun i => orbit v (119510+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x357
