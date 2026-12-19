import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x493 115 0xc00d00e00f01001101201301401500000000100200000000100200300400500000100200300400500600700800900000100200300400000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 1216
#last_grid gridRef13x493 runRef13x493

namespace Ref13x493
def rule := Lift.literal 114 [11, 24, 37, 50, 63, 75, 76, 78, 83, 93, 99, 100, 103, 104]
def split : Second.Split 11 := ⟨4,1,1,4,8,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-5),.east⟩
def schedule := 0xc00d00e00f01001101201301401500000000100200000000100200300400500000100200300400500600700800900000100200300400000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 115 schedule :=
  Lift.checked (k:=114) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 83, 93, 99, 100, 103, 104]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=114) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 83, 93, 99, 100, 103, 104]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 115 schedule 1216 (start 12) gridRef13x493 := runRef13x493

theorem grid : Lift.gate 115 20 12 frame split 17794
    (Carrier.stop 115 schedule gridRef13x493) = true := by decide +kernel

theorem entered : Lift.Entry rule 17794 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,27,27⟩ 114 12 17794
    (Carrier.stop 115 schedule gridRef13x493) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17794 ≤ 114 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17794 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 104 [11, 24, 37, 50, 63, 75, 76, 78, 83, 93, 99, 100, 103, 104]

theorem transferred : RawEntry witness split 17794 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17794 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17794 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17794) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17794+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17794) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 114 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17794 frame ∧
      Highway (fun i => orbit v (17794+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=114) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x493
