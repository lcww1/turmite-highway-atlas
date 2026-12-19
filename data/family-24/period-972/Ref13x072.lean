import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x072 144 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000000000100200300400500600000100000100000100000100200300400000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 2556
#last_grid gridRef13x072 runRef13x072

namespace Ref13x072
def rule := Lift.literal 143 [11, 24, 37, 50, 63, 75, 76, 78, 83, 85, 87, 89, 96, 97, 98, 99, 102, 103, 104, 105, 117, 130]
def split : Second.Split 11 := ⟨0,6,0,8,3,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,3),.north⟩
def schedule := 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000000000100200300400500600000100000100000100000100200300400000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 144 schedule :=
  Lift.checked (k:=143) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 83, 85, 87, 89, 96, 97, 98, 99, 102, 103, 104, 105, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=143) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 83, 85, 87, 89, 96, 97, 98, 99, 102, 103, 104, 105, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 144 schedule 2556 (start 18) gridRef13x072 := runRef13x072

theorem grid : Lift.gate 144 20 18 frame split 27399
    (Carrier.stop 144 schedule gridRef13x072) = true := by decide +kernel

theorem entered : Lift.Entry rule 27399 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-17,32,29⟩ 143 18 27399
    (Carrier.stop 144 schedule gridRef13x072) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27399 ≤ 143 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27399 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 78, 83, 85, 87, 89, 96, 97, 98, 99, 102, 103, 104, 105]

theorem transferred : RawEntry witness split 27399 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27399 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27399 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27399) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27399+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27399) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 143 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27399 frame ∧
      Highway (fun i => orbit v (27399+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=143) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x072
