import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x240 154 0xc00d00e00f01001101201301401500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000100000000000000100000100200000100200300400000100200000000100200300400000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 13 "" 16384 3119
#last_grid gridRef13x240 runRef13x240

namespace Ref13x240
def rule := Lift.literal 153 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 84, 85, 88, 93, 96, 98, 99, 100, 101, 103, 105, 117, 130, 143]
def split : Second.Split 11 := ⟨6,9,11,2,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101201301401500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000100000000000000100000100200000100200300400000100200000000100200300400000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 84, 85, 88, 93, 96, 98, 99, 100, 101, 103, 105, 117, 130, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=153) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 84, 85, 88, 93, 96, 98, 99, 100, 101, 103, 105, 117, 130, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 3119 (start 13) gridRef13x240 := runRef13x240

theorem grid : Lift.gate 154 14 13 frame split 32911
    (Carrier.stop 154 schedule gridRef13x240) = true := by decide +kernel

theorem entered : Lift.Entry rule 32911 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-19,35,34⟩ 153 13 32911
    (Carrier.stop 154 schedule gridRef13x240) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32911 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32911 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 84, 85, 88, 93, 96, 98, 99, 100, 101, 103, 105]

theorem transferred : RawEntry witness split 32911 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32911 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32911 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=32911) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32911+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=32911) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32911 frame ∧
      Highway (fun i => orbit v (32911+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x240
