import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder023 108 0xb00000100000100200300400500600000100200300000000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1321
#last_grid gridOrder023 runOrder023

namespace Order023
def rule := Lift.literal 107 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 97, 104, 106]
def split : Second.Split 10 := ⟨7,6,9,0,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000100000100200300400500600000100200300000000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 108 schedule :=
  Lift.checked (k:=107) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 97, 104, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=107) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 97, 104, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 108 schedule 1321 (start 11) gridOrder023 := runOrder023

theorem grid : Lift.gate 108 14 11 frame split 14895
    (Carrier.stop 108 schedule gridOrder023) = true := by decide +kernel

theorem entered : Lift.Entry rule 14895 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,25,27⟩ 107 11 14895
    (Carrier.stop 108 schedule gridOrder023) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14895 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14895 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 106 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 97, 104, 106]

theorem transferred : RawEntry witness split 14895 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14895 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14895 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14895) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14895+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14895) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14895 frame ∧
      Highway (fun i => orbit v (14895+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order023
