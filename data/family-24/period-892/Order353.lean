import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder353 146 0xb00c00000100200000100200300000000000100000100000000000000000100200000100200000100200000000000000000000100000100200300400500600700800900a00b00000100000000100200300400000100200300000000100000100000100200300400500600700000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 5318
#last_grid gridOrder353 runOrder353

namespace Order353
def rule := Lift.literal 145 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 110, 112, 113, 114, 115, 116, 117, 120, 123, 126, 127, 128, 129, 130, 132, 134, 135, 136, 140, 143]
def split : Second.Split 10 := ⟨3,5,1,4,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xb00c00000100200000100200300000000000100000100000000000000000100200000100200000100200000000000000000000100000100200300400500600700800900a00b00000100000000100200300400000100200300000000100000100000100200300400500600700000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 110, 112, 113, 114, 115, 116, 117, 120, 123, 126, 127, 128, 129, 130, 132, 134, 135, 136, 140, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=145) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 110, 112, 113, 114, 115, 116, 117, 120, 123, 126, 127, 128, 129, 130, 132, 134, 135, 136, 140, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 5318 (start 17) gridOrder353 := runOrder353

theorem grid : Lift.gate 146 13 17 frame split 52629
    (Carrier.stop 146 schedule gridOrder353) = true := by decide +kernel

theorem entered : Lift.Entry rule 52629 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-21,44,46⟩ 145 17 52629
    (Carrier.stop 146 schedule gridOrder353) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52629 ≤ 145 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52629 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 83, 85, 86, 90, 95, 96, 98, 110, 112, 113, 114, 115, 116, 117, 120, 123, 126, 127, 128, 129, 130, 132, 134, 135, 136, 140, 143]

theorem transferred : RawEntry witness split 52629 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52629 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52629 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=52629) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52629+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=52629) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 145 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52629 frame ∧
      Highway (fun i => orbit v (52629+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=145) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order353
