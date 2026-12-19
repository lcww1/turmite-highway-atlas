import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x422 168 0xf00000000100000000000000100200000000000000000100200000100200300000100000000100000000100200000000100200000100200000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 14 "" 16384 2905
#last_grid gridRef16x422 runRef16x422

namespace Ref16x422
def rule := Lift.literal 167 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 133, 136, 137, 140, 141, 143, 144, 146, 150, 153, 154, 155, 156, 157, 160, 161, 162, 163, 165, 166]
def split : Second.Split 14 := ⟨2,2,2,9,10,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xf00000000100000000000000100200000000000000000100200000100200300000100000000100000000100200000000100200000100200000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 133, 136, 137, 140, 141, 143, 144, 146, 150, 153, 154, 155, 156, 157, 160, 161, 162, 163, 165, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=167) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 133, 136, 137, 140, 141, 143, 144, 146, 150, 153, 154, 155, 156, 157, 160, 161, 162, 163, 165, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 2905 (start 14) gridRef16x422 := runRef16x422

theorem grid : Lift.gate 168 13 14 frame split 28231
    (Carrier.stop 168 schedule gridRef16x422) = true := by decide +kernel

theorem entered : Lift.Entry rule 28231 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,24,29⟩ 167 14 28231
    (Carrier.stop 168 schedule gridRef16x422) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28231 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28231 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 133, 136, 137, 140, 141, 143, 144, 146, 150, 153, 154, 155, 156, 157, 160, 161, 162, 163, 165, 166]

theorem transferred : RawEntry witness split 28231 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28231 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28231 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=28231) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28231+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=28231) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28231 frame ∧
      Highway (fun i => orbit v (28231+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x422
