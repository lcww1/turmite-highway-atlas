import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x008 136 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000100000000000100200300400500600000100000000100200000000000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 1996
#last_grid gridRef13x008 runRef13x008

namespace Ref13x008
def rule := Lift.literal 135 [11, 24, 37, 50, 63, 76, 83, 84, 85, 88, 89, 91, 98, 99, 100, 102, 103, 105, 117, 130]
def split : Second.Split 11 := ⟨8,9,3,0,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000100000000000100200300400500600000100000000100200000000000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[11, 24, 37, 50, 63, 76, 83, 84, 85, 88, 89, 91, 98, 99, 100, 102, 103, 105, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=135) (rs:=[11, 24, 37, 50, 63, 76, 83, 84, 85, 88, 89, 91, 98, 99, 100, 102, 103, 105, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 1996 (start 21) gridRef13x008 := runRef13x008

theorem grid : Lift.gate 136 13 21 frame split 25769
    (Carrier.stop 136 schedule gridRef13x008) = true := by decide +kernel

theorem entered : Lift.Entry rule 25769 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,27,34⟩ 135 21 25769
    (Carrier.stop 136 schedule gridRef13x008) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25769 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25769 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 83, 84, 85, 88, 89, 91, 98, 99, 100, 102, 103, 105]

theorem transferred : RawEntry witness split 25769 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25769 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25769 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=25769) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25769+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=25769) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25769 frame ∧
      Highway (fun i => orbit v (25769+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x008
