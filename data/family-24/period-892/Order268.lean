import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder268 155 0xb00c00000100000000100000000100000100000100200300000000100200300000100200000100200000000100000100200000100200000100000000100000100200300000100000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 15 "" 16384 3868
#last_grid gridOrder268 runOrder268

namespace Order268
def rule := Lift.literal 154 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 109, 113, 115, 116, 118, 121, 124, 126, 127, 130, 133, 137, 138, 142, 144, 146, 147, 149, 150, 152]
def split : Second.Split 10 := ⟨5,2,6,2,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xb00c00000100000000100000000100000100000100200300000000100200300000100200000100200000000100000100200000100200000100000000100000100200300000100000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 109, 113, 115, 116, 118, 121, 124, 126, 127, 130, 133, 137, 138, 142, 144, 146, 147, 149, 150, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 109, 113, 115, 116, 118, 121, 124, 126, 127, 130, 133, 137, 138, 142, 144, 146, 147, 149, 150, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 3868 (start 15) gridOrder268 := runOrder268

theorem grid : Lift.gate 155 18 15 frame split 32253
    (Carrier.stop 155 schedule gridOrder268) = true := by decide +kernel

theorem entered : Lift.Entry rule 32253 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-24,31,37⟩ 154 15 32253
    (Carrier.stop 155 schedule gridOrder268) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32253 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32253 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 109, 113, 115, 116, 118, 121, 124, 126, 127, 130, 133, 137, 138, 142, 144, 146, 147, 149, 150, 152]

theorem transferred : RawEntry witness split 32253 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32253 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32253 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32253) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32253+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32253) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32253 frame ∧
      Highway (fun i => orbit v (32253+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order268
