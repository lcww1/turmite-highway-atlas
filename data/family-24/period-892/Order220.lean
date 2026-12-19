import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder220 123 0xb00c00d00e00f01001101201301401501600000100200300400500600700800900a00000100200000000000100200300000000000100000000100000000100200000000100200300400500600000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1391
#last_grid gridOrder220 runOrder220

namespace Order220
def rule := Lift.literal 122 [10, 22, 34, 46, 58, 69, 70, 71, 78, 79, 82, 83, 85, 86, 88, 89, 90, 94, 95, 96, 99, 110]
def split : Second.Split 10 := ⟨5,6,10,2,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00d00e00f01001101201301401501600000100200300400500600700800900a00000100200000000000100200300000000000100000000100000000100200000000100200300400500600000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 123 schedule :=
  Lift.checked (k:=122) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 78, 79, 82, 83, 85, 86, 88, 89, 90, 94, 95, 96, 99, 110]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=122) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 78, 79, 82, 83, 85, 86, 88, 89, 90, 94, 95, 96, 99, 110]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 123 schedule 1391 (start 11) gridOrder220 := runOrder220

theorem grid : Lift.gate 123 14 11 frame split 14363
    (Carrier.stop 123 schedule gridOrder220) = true := by decide +kernel

theorem entered : Lift.Entry rule 14363 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,25,25⟩ 122 11 14363
    (Carrier.stop 123 schedule gridOrder220) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14363 ≤ 122 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14363 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 78, 79, 82, 83, 85, 86, 88, 89, 90, 94, 95, 96, 99]

theorem transferred : RawEntry witness split 14363 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14363 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14363 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14363) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14363+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14363) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 122 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14363 frame ∧
      Highway (fun i => orbit v (14363+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=122) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order220
