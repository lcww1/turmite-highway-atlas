import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder367 163 0xb00c00d00000100200000100000000100200000000000000000100000100200300000100000000100000000100200000100200300400500000000000000000000000100000000100000000100000000100000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 5061
#last_grid gridOrder367 runOrder367

namespace Order367
def rule := Lift.literal 162 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 113, 114, 116, 117, 119, 120, 121, 122, 123, 124, 125, 131, 134, 135, 137, 138, 140, 144, 146, 147, 148, 149, 150, 153, 154, 156, 159]
def split : Second.Split 10 := ⟨3,6,4,4,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-19),.south⟩
def schedule := 0xb00c00d00000100200000100000000100200000000000000000100000100200300000100000000100000000100200000100200300400500000000000000000000000100000000100000000100000000100000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 113, 114, 116, 117, 119, 120, 121, 122, 123, 124, 125, 131, 134, 135, 137, 138, 140, 144, 146, 147, 148, 149, 150, 153, 154, 156, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=162) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 113, 114, 116, 117, 119, 120, 121, 122, 123, 124, 125, 131, 134, 135, 137, 138, 140, 144, 146, 147, 148, 149, 150, 153, 154, 156, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 5061 (start 22) gridOrder367 := runOrder367

theorem grid : Lift.gate 163 13 22 frame split 37859
    (Carrier.stop 163 schedule gridOrder367) = true := by decide +kernel

theorem entered : Lift.Entry rule 37859 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,37,32⟩ 162 22 37859
    (Carrier.stop 163 schedule gridOrder367) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37859 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37859 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 113, 114, 116, 117, 119, 120, 121, 122, 123, 124, 125, 131, 134, 135, 137, 138, 140, 144, 146, 147, 148, 149, 150, 153, 154, 156, 159]

theorem transferred : RawEntry witness split 37859 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37859 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37859 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37859) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37859+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37859) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37859 frame ∧
      Highway (fun i => orbit v (37859+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order367
