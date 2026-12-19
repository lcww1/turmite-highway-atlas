import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1067 224 0xf01001100000100200300000100200000000100200300000000000000000100000100200000000000100200300000100000000000100000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 33 "" 16384 13805
#last_grid gridRef16x1067 runRef16x1067

namespace Ref16x1067
def rule := Lift.literal 223 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 197, 198, 199, 202, 204, 205, 206, 207, 208, 212, 213, 216, 220]
def split : Second.Split 14 := ⟨5,6,2,6,6,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-25,25),.west⟩
def schedule := 0xf01001100000100200300000100200000000100200300000000000000000100000100200000000000100200300000100000000000100000100000100200300000000000100200300400000000000000000000000100000100200000100000100200300400500000000100000100200000000100000000000100200000000000100200300400500600000100200000100200300000000000000100000100000000100000100200000000100000100200000100000000100200300400000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 197, 198, 199, 202, 204, 205, 206, 207, 208, 212, 213, 216, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=223) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 197, 198, 199, 202, 204, 205, 206, 207, 208, 212, 213, 216, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 13805 (start 33) gridRef16x1067 := runRef16x1067

theorem grid : Lift.gate 224 15 33 frame split 115550
    (Carrier.stop 224 schedule gridRef16x1067) = true := by decide +kernel

theorem entered : Lift.Entry rule 115550 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-14,53,43⟩ 223 33 115550
    (Carrier.stop 224 schedule gridRef16x1067) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 115550 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 115550 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [14, 30, 46, 62, 78, 93, 94, 98, 103, 104, 106, 109, 111, 112, 115, 117, 118, 120, 122, 123, 124, 125, 129, 132, 139, 140, 141, 144, 145, 146, 148, 149, 152, 154, 155, 161, 163, 166, 168, 169, 170, 171, 172, 173, 174, 179, 180, 181, 185, 187, 189, 190, 191, 193, 197, 198, 199, 202, 204, 205, 206, 207, 208, 212, 213, 216, 220]

theorem transferred : RawEntry witness split 115550 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 115550 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 115550 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=115550) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (115550+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=115550) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 115550 frame ∧
      Highway (fun i => orbit v (115550+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1067
