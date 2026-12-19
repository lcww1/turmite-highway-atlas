import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder378 156 0xb00000100000100000000000100000100000000000100000100000000100200000000100200000100000100000100000000000000000000000000100000100000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 4520
#last_grid gridOrder378 runOrder378

namespace Order378
def rule := Lift.literal 155 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 115, 117, 118, 119, 120, 121, 122, 123, 124, 126, 128, 130, 133, 134, 137, 138, 140, 142, 143, 144, 146, 148, 149, 150, 152, 154]
def split : Second.Split 10 := ⟨4,1,6,3,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xb00000100000100000000000100000100000000000100000100000000100200000000100200000100000100000100000000000000000000000000100000100000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 156 schedule :=
  Lift.checked (k:=155) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 115, 117, 118, 119, 120, 121, 122, 123, 124, 126, 128, 130, 133, 134, 137, 138, 140, 142, 143, 144, 146, 148, 149, 150, 152, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=155) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 115, 117, 118, 119, 120, 121, 122, 123, 124, 126, 128, 130, 133, 134, 137, 138, 140, 142, 143, 144, 146, 148, 149, 150, 152, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 156 schedule 4520 (start 21) gridOrder378 := runOrder378

theorem grid : Lift.gate 156 14 21 frame split 33413
    (Carrier.stop 156 schedule gridOrder378) = true := by decide +kernel

theorem entered : Lift.Entry rule 33413 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,33,35⟩ 155 21 33413
    (Carrier.stop 156 schedule gridOrder378) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33413 ≤ 155 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33413 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 115, 117, 118, 119, 120, 121, 122, 123, 124, 126, 128, 130, 133, 134, 137, 138, 140, 142, 143, 144, 146, 148, 149, 150, 152, 154]

theorem transferred : RawEntry witness split 33413 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33413 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33413 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33413) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33413+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33413) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 155 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33413 frame ∧
      Highway (fun i => orbit v (33413+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=155) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order378
