import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder028 131 0xb00000100000000100200300000100000000000000000000000000000000100000100200300400500000100000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3356
#last_grid gridOrder028 runOrder028

namespace Order028
def rule := Lift.literal 130 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 103, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 126, 127, 129]
def split : Second.Split 10 := ⟨0,2,6,7,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00000100000000100200300000100000000000000000000000000000000100000100200300400500000100000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 131 schedule :=
  Lift.checked (k:=130) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 103, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 126, 127, 129]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=130) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 103, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 126, 127, 129]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 131 schedule 3356 (start 21) gridOrder028 := runOrder028

theorem grid : Lift.gate 131 13 21 frame split 28177
    (Carrier.stop 131 schedule gridOrder028) = true := by decide +kernel

theorem entered : Lift.Entry rule 28177 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,33,31⟩ 130 21 28177
    (Carrier.stop 131 schedule gridOrder028) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28177 ≤ 130 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28177 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 129 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 103, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 126, 127, 129]

theorem transferred : RawEntry witness split 28177 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28177 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28177 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28177) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28177+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28177) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 130 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28177 frame ∧
      Highway (fun i => orbit v (28177+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=130) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order028
