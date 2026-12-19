import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x431 234 0xf00000100000000000100000100000100000100200000100000000100000000100000100200000100000000000100200300000100000000100200300400500600700800000100000100000100000100000000000100200000000100000100200000100200000000100200000000000100000100000000000000100200000100200000100000100200000000100200000000100200300000000100200000100200000000100000000000000000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 20821
#last_grid gridRef16x431 runRef16x431

namespace Ref16x431
def rule := Lift.literal 233 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 205, 206, 208, 211, 213, 214, 216, 217, 219, 222, 224, 226, 228, 229, 230, 232]
def split : Second.Split 14 := ⟨9,10,3,2,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,18),.north⟩
def schedule := 0xf00000100000000000100000100000100000100200000100000000100000000100000100200000100000000000100200300000100000000100200300400500600700800000100000100000100000100000000000100200000000100000100200000100200000000100200000000000100000100000000000000100200000100200000100000100200000000100200000000100200300000000100200000100200000000100000000000000000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 205, 206, 208, 211, 213, 214, 216, 217, 219, 222, 224, 226, 228, 229, 230, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=233) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 205, 206, 208, 211, 213, 214, 216, 217, 219, 222, 224, 226, 228, 229, 230, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 20821 (start 26) gridRef16x431 := runRef16x431

theorem grid : Lift.gate 234 19 26 frame split 140365
    (Carrier.stop 234 schedule gridRef16x431) = true := by decide +kernel

theorem entered : Lift.Entry rule 140365 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-30,47,56⟩ 233 26 140365
    (Carrier.stop 234 schedule gridRef16x431) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 140365 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 140365 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 104, 105, 107, 108, 114, 115, 116, 117, 119, 120, 121, 122, 123, 125, 126, 129, 132, 133, 137, 138, 141, 142, 145, 147, 150, 153, 154, 155, 156, 158, 160, 161, 162, 165, 166, 169, 172, 174, 175, 178, 179, 180, 182, 184, 186, 188, 197, 198, 200, 204, 205, 206, 208, 211, 213, 214, 216, 217, 219, 222, 224, 226, 228, 229, 230, 232]

theorem transferred : RawEntry witness split 140365 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 140365 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 140365 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=140365) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (140365+i)) 1212 (2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=140365) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 140365 frame ∧
      Highway (fun i => orbit v (140365+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x431
