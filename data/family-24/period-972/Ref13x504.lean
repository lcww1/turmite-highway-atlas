import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x504 135 0xc00d00e00f00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1567
#last_grid gridRef13x504 runRef13x504

namespace Ref13x504
def rule := Lift.literal 134 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 87, 88, 90, 94, 95, 97, 100, 101, 117, 130]
def split : Second.Split 11 := ⟨4,7,11,4,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 135 schedule :=
  Lift.checked (k:=134) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 87, 88, 90, 94, 95, 97, 100, 101, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=134) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 87, 88, 90, 94, 95, 97, 100, 101, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 135 schedule 1567 (start 11) gridRef13x504 := runRef13x504

theorem grid : Lift.gate 135 13 11 frame split 16463
    (Carrier.stop 135 schedule gridRef13x504) = true := by decide +kernel

theorem entered : Lift.Entry rule 16463 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,25⟩ 134 11 16463
    (Carrier.stop 135 schedule gridRef13x504) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16463 ≤ 134 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16463 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 87, 88, 90, 94, 95, 97, 100, 101]

theorem transferred : RawEntry witness split 16463 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16463 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16463 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=16463) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16463+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=16463) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 134 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16463 frame ∧
      Highway (fun i => orbit v (16463+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=134) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x504
