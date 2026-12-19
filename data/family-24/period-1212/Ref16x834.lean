import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x834 235 0xf00000000100000000100200000100200300000100200000000100200000000000100000100200000100200000000000100200300000100000000100200000100000100200000100000100200000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 11281
#last_grid gridRef16x834 runRef16x834

namespace Ref16x834
def rule := Lift.literal 234 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 211, 213, 214, 215, 218, 219, 222, 226, 229, 230, 232, 233]
def split : Second.Split 14 := ⟨7,9,5,4,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000000100000000100200000100200300000100200000000100200000000000100000100200000100200000000000100200300000100000000100200000100000100200000100000100200000000100000000000000000000100200300000000000100200300000000100000100000000100200000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 211, 213, 214, 215, 218, 219, 222, 226, 229, 230, 232, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=234) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 211, 213, 214, 215, 218, 219, 222, 226, 229, 230, 232, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 11281 (start 23) gridRef16x834 := runRef16x834

theorem grid : Lift.gate 235 42 23 frame split 94480
    (Carrier.stop 235 schedule gridRef16x834) = true := by decide +kernel

theorem entered : Lift.Entry rule 94480 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-28,43,56⟩ 234 23 94480
    (Carrier.stop 235 schedule gridRef16x834) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 94480 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 94480 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 159, 160, 162, 164, 165, 169, 170, 171, 175, 176, 177, 178, 179, 180, 182, 183, 186, 188, 191, 193, 196, 197, 199, 203, 204, 205, 208, 211, 213, 214, 215, 218, 219, 222, 226, 229, 230, 232, 233]

theorem transferred : RawEntry witness split 94480 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 94480 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 94480 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=94480) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (94480+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=94480) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 94480 frame ∧
      Highway (fun i => orbit v (94480+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x834
