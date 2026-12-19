import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder138 155 0xb00c00d00e00000000100200000000100200300400500600000000100200000000100000100000000100200300400500600000100200000100200300000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 4829
#last_grid gridOrder138 runOrder138

namespace Order138
def rule := Lift.literal 154 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 128, 129, 131, 133, 134, 137, 138, 145, 146, 149, 150]
def split : Second.Split 10 := ⟨6,5,4,1,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00d00e00000000100200000000100200300400500600000000100200000000100000100000000100200300400500600000100200000100200300000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 128, 129, 131, 133, 134, 137, 138, 145, 146, 149, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 128, 129, 131, 133, 134, 137, 138, 145, 146, 149, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 4829 (start 21) gridOrder138 := runOrder138

theorem grid : Lift.gate 155 13 21 frame split 40431
    (Carrier.stop 155 schedule gridOrder138) = true := by decide +kernel

theorem entered : Lift.Entry rule 40431 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,42,34⟩ 154 21 40431
    (Carrier.stop 155 schedule gridOrder138) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40431 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40431 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 128, 129, 131, 133, 134, 137, 138, 145, 146, 149, 150]

theorem transferred : RawEntry witness split 40431 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40431 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40431 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40431) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40431+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40431) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40431 frame ∧
      Highway (fun i => orbit v (40431+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order138
