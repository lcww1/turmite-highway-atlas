import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder229 144 0xb00c00000100200300400500600000000000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500000000000100000100200000000000000000000100000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 1948
#last_grid gridOrder229 runOrder229

namespace Order229
def rule := Lift.literal 143 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 132, 133, 134, 141]
def split : Second.Split 10 := ⟨5,6,1,2,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xb00c00000100200300400500600000000000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500000000000100000100200000000000000000000100000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 144 schedule :=
  Lift.checked (k:=143) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 132, 133, 134, 141]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=143) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 132, 133, 134, 141]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 144 schedule 1948 (start 12) gridOrder229 := runOrder229

theorem grid : Lift.gate 144 18 12 frame split 20658
    (Carrier.stop 144 schedule gridOrder229) = true := by decide +kernel

theorem entered : Lift.Entry rule 20658 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,29,28⟩ 143 12 20658
    (Carrier.stop 144 schedule gridOrder229) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20658 ≤ 143 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20658 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 141 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 81, 82, 83, 84, 85, 86, 89, 91, 92, 93, 99, 110, 122, 132, 133, 134, 141]

theorem transferred : RawEntry witness split 20658 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20658 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20658 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20658) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20658+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20658) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 143 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20658 frame ∧
      Highway (fun i => orbit v (20658+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=143) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order229
