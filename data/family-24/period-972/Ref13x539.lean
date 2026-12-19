import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x539 137 0xc00d00e00f01001100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000100200300400500600000000000100200000000100200300400500000000100200000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1803
#last_grid gridRef13x539 runRef13x539

namespace Ref13x539
def rule := Lift.literal 136 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 82, 83, 89, 90, 93, 94, 95, 102, 103, 104, 117, 130]
def split : Second.Split 11 := ⟨4,4,11,4,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000100200300400500600000000000100200000000100200300400500000000100200000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 137 schedule :=
  Lift.checked (k:=136) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 82, 83, 89, 90, 93, 94, 95, 102, 103, 104, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=136) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 82, 83, 89, 90, 93, 94, 95, 102, 103, 104, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 137 schedule 1803 (start 11) gridRef13x539 := runRef13x539

theorem grid : Lift.gate 137 13 11 frame split 20047
    (Carrier.stop 137 schedule gridRef13x539) = true := by decide +kernel

theorem entered : Lift.Entry rule 20047 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,26⟩ 136 11 20047
    (Carrier.stop 137 schedule gridRef13x539) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20047 ≤ 136 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20047 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 82, 83, 89, 90, 93, 94, 95, 102, 103, 104]

theorem transferred : RawEntry witness split 20047 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20047 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20047 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20047) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20047+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20047) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 136 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20047 frame ∧
      Highway (fun i => orbit v (20047+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=136) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x539
