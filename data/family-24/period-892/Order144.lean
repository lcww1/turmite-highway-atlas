import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder144 148 0xb00c00000000100200000000100200300000000100200300400000000000100200300000100200000000000100000100200300400500600000100200300400500600700800900a00b00c00d00000100000100200300000100200300400000000100000100200000000000000100200300400000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 4526
#last_grid gridOrder144 runOrder144

namespace Order144
def rule := Lift.literal 147 [10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 117, 119, 120, 121, 124, 128, 129, 130, 135, 136, 140, 141, 144, 145]
def split : Second.Split 10 := ⟨1,4,1,6,4,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xb00c00000000100200000000100200300000000100200300400000000000100200300000100200000000000100000100200300400500600000100200300400500600700800900a00b00c00d00000100000100200300000100200300400000000100000100200000000000000100200300400000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 117, 119, 120, 121, 124, 128, 129, 130, 135, 136, 140, 141, 144, 145]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 117, 119, 120, 121, 124, 128, 129, 130, 135, 136, 140, 141, 144, 145]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 4526 (start 16) gridOrder144 := runOrder144

theorem grid : Lift.gate 148 13 16 frame split 40529
    (Carrier.stop 148 schedule gridOrder144) = true := by decide +kernel

theorem entered : Lift.Entry rule 40529 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-21,35,36⟩ 147 16 40529
    (Carrier.stop 148 schedule gridOrder144) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40529 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40529 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 145 [10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 117, 119, 120, 121, 124, 128, 129, 130, 135, 136, 140, 141, 144, 145]

theorem transferred : RawEntry witness split 40529 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40529 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40529 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40529) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40529+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40529) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40529 frame ∧
      Highway (fun i => orbit v (40529+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order144
