import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x150 227 0xf01001100000000000100200000100200000000000000100200300400000100200000100200300400000000000100000100200300400500000100000000000000000100000000000000100200000100200000100200000000000000100200300000100200000000000100000100200300400000100200000100000000100000100000100200000100000100000000100200000100000000000000100200000000000000000000000100200300000000100200000000100200000000100000000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 28 "" 16384 15907
#last_grid gridRef16x150 runRef16x150

namespace Ref16x150
def rule := Lift.literal 226 [14, 30, 46, 62, 78, 94, 95, 97, 99, 100, 102, 103, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 121, 124, 125, 126, 127, 129, 132, 133, 135, 137, 140, 142, 144, 145, 147, 150, 155, 157, 158, 159, 162, 166, 167, 168, 169, 172, 175, 178, 179, 180, 181, 183, 184, 185, 186, 187, 189, 195, 197, 198, 199, 204, 207, 212, 213, 214, 215, 218, 221, 222, 223]
def split : Second.Split 14 := ⟨11,2,14,0,10,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,19),.west⟩
def schedule := 0xf01001100000000000100200000100200000000000000100200300400000100200000100200300400000000000100000100200300400500000100000000000000000100000000000000100200000100200000100200000000000000100200300000100200000000000100000100200300400000100200000100000000100000100000100200000100000100000000100200000100000000000000100200000000000000000000000100200300000000100200000000100200000000100000000100000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[14, 30, 46, 62, 78, 94, 95, 97, 99, 100, 102, 103, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 121, 124, 125, 126, 127, 129, 132, 133, 135, 137, 140, 142, 144, 145, 147, 150, 155, 157, 158, 159, 162, 166, 167, 168, 169, 172, 175, 178, 179, 180, 181, 183, 184, 185, 186, 187, 189, 195, 197, 198, 199, 204, 207, 212, 213, 214, 215, 218, 221, 222, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=226) (rs:=[14, 30, 46, 62, 78, 94, 95, 97, 99, 100, 102, 103, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 121, 124, 125, 126, 127, 129, 132, 133, 135, 137, 140, 142, 144, 145, 147, 150, 155, 157, 158, 159, 162, 166, 167, 168, 169, 172, 175, 178, 179, 180, 181, 183, 184, 185, 186, 187, 189, 195, 197, 198, 199, 204, 207, 212, 213, 214, 215, 218, 221, 222, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 15907 (start 28) gridRef16x150 := runRef16x150

theorem grid : Lift.gate 227 18 28 frame split 122670
    (Carrier.stop 227 schedule gridRef16x150) = true := by decide +kernel

theorem entered : Lift.Entry rule 122670 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-19,53,45⟩ 226 28 122670
    (Carrier.stop 227 schedule gridRef16x150) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 122670 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 122670 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 223 [14, 30, 46, 62, 78, 94, 95, 97, 99, 100, 102, 103, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 121, 124, 125, 126, 127, 129, 132, 133, 135, 137, 140, 142, 144, 145, 147, 150, 155, 157, 158, 159, 162, 166, 167, 168, 169, 172, 175, 178, 179, 180, 181, 183, 184, 185, 186, 187, 189, 195, 197, 198, 199, 204, 207, 212, 213, 214, 215, 218, 221, 222, 223]

theorem transferred : RawEntry witness split 122670 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 122670 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 122670 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=122670) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (122670+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=122670) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 122670 frame ∧
      Highway (fun i => orbit v (122670+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x150
