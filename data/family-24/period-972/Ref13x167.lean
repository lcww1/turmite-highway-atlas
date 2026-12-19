import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x167 143 0xc00d00e00f01001101201301401501601700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100200300400000100000000000100000000100200000100000100200300400500000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 1461
#last_grid gridRef13x167 runRef13x167

namespace Ref13x167
def rule := Lift.literal 142 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 86, 88, 91, 92, 94, 95, 96, 98, 103, 104, 117, 130]
def split : Second.Split 11 := ⟨1,3,11,7,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,2),.north⟩
def schedule := 0xc00d00e00f01001101201301401501601700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100200300400000100000000000100000000100200000100000100200300400500000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 143 schedule :=
  Lift.checked (k:=142) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 86, 88, 91, 92, 94, 95, 96, 98, 103, 104, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=142) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 86, 88, 91, 92, 94, 95, 96, 98, 103, 104, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 143 schedule 1461 (start 12) gridRef13x167 := runRef13x167

theorem grid : Lift.gate 143 15 12 frame split 16761
    (Carrier.stop 143 schedule gridRef13x167) = true := by decide +kernel

theorem entered : Lift.Entry rule 16761 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-19,24,25⟩ 142 12 16761
    (Carrier.stop 143 schedule gridRef13x167) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16761 ≤ 142 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16761 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 86, 88, 91, 92, 94, 95, 96, 98, 103, 104]

theorem transferred : RawEntry witness split 16761 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16761 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16761 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=16761) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16761+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=16761) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 142 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16761 frame ∧
      Highway (fun i => orbit v (16761+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=142) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x167
