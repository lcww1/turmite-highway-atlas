import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x120 180 0xc00d00e00f01001101201301401500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 5787
#last_grid gridRef13x120 runRef13x120

namespace Ref13x120
def rule := Lift.literal 179 [11, 24, 37, 50, 63, 75, 76, 77, 81, 86, 88, 94, 96, 103, 105, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨7,9,11,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101201301401500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 86, 88, 94, 96, 103, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=179) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 86, 88, 94, 96, 103, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 5787 (start 11) gridRef13x120 := runRef13x120

theorem grid : Lift.gate 180 14 11 frame split 63971
    (Carrier.stop 180 schedule gridRef13x120) = true := by decide +kernel

theorem entered : Lift.Entry rule 63971 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,39,42⟩ 179 11 63971
    (Carrier.stop 180 schedule gridRef13x120) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63971 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63971 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 81, 86, 88, 94, 96, 103, 105]

theorem transferred : RawEntry witness split 63971 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63971 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63971 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=63971) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63971+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=63971) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63971 frame ∧
      Highway (fun i => orbit v (63971+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x120
