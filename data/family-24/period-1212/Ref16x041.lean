import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x041 221 0xf01000000000000100200000000000000100000100000000000100200300000100000000100200300400500600700800000100000100000100000100000000000100200000000100000100200000100200000000100200000000000100000100000000000000100200000100200000100000100200000000100200000000100200300000000100200000100200000000100000000000000000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 28 "" 16384 17492
#last_grid gridRef16x041 runRef16x041

namespace Ref16x041
def rule := Lift.literal 220 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 205, 206, 208, 210, 211, 212, 213, 216, 217, 218]
def split : Second.Split 14 := ⟨0,2,11,11,10,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,19),.north⟩
def schedule := 0xf01000000000000100200000000000000100000100000000000100200300000100000000100200300400500600700800000100000100000100000100000000000100200000000100000100200000100200000000100200000000000100000100000000000000100200000100200000100000100200000000100200000000100200300000000100200000100200000000100000000000000000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 205, 206, 208, 210, 211, 212, 213, 216, 217, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=220) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 205, 206, 208, 210, 211, 212, 213, 216, 217, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 17492 (start 28) gridRef16x041 := runRef16x041

theorem grid : Lift.gate 221 13 28 frame split 132327
    (Carrier.stop 221 schedule gridRef16x041) = true := by decide +kernel

theorem entered : Lift.Entry rule 132327 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-30,50,51⟩ 220 28 132327
    (Carrier.stop 221 schedule gridRef16x041) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 132327 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 132327 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 205, 206, 208, 210, 211, 212, 213, 216, 217, 218]

theorem transferred : RawEntry witness split 132327 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 132327 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 132327 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=132327) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (132327+i)) 1212 (2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=132327) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 132327 frame ∧
      Highway (fun i => orbit v (132327+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x041
