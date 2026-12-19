import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x398 152 0xc00d00000100000000000100000100200300400500000100000100200000100200300400000100000000100200300400500600000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 14 "" 16384 1877
#last_grid gridRef13x398 runRef13x398

namespace Ref13x398
def rule := Lift.literal 151 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 124, 125, 127, 132, 135, 137, 143, 145, 146, 147, 149]
def split : Second.Split 11 := ⟨3,3,2,5,6,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xc00d00000100000000000100000100200300400500000100000100200000100200300400000100000000100200300400500600000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 124, 125, 127, 132, 135, 137, 143, 145, 146, 147, 149]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=151) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 124, 125, 127, 132, 135, 137, 143, 145, 146, 147, 149]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 1877 (start 14) gridRef13x398 := runRef13x398

theorem grid : Lift.gate 152 13 14 frame split 20663
    (Carrier.stop 152 schedule gridRef13x398) = true := by decide +kernel

theorem entered : Lift.Entry rule 20663 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,22,28⟩ 151 14 20663
    (Carrier.stop 152 schedule gridRef13x398) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20663 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20663 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 149 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 124, 125, 127, 132, 135, 137, 143, 145, 146, 147, 149]

theorem transferred : RawEntry witness split 20663 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20663 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20663 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20663) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20663+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20663) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20663 frame ∧
      Highway (fun i => orbit v (20663+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x398
