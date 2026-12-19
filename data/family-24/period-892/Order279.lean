import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder279 143 0xb00c00000100000000100000100200300000000000100200000000000000000000000000100200000100200000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 34 "" 16384 6500
#last_grid gridOrder279 runOrder279

namespace Order279
def rule := Lift.literal 142 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 116, 119, 120, 121, 122, 123, 124, 125, 126, 129, 130, 131, 135, 137, 138, 140]
def split : Second.Split 10 := ⟨5,1,6,2,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xb00c00000100000000100000100200300000000000100200000000000000000000000000100200000100200000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 143 schedule :=
  Lift.checked (k:=142) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 116, 119, 120, 121, 122, 123, 124, 125, 126, 129, 130, 131, 135, 137, 138, 140]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=142) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 116, 119, 120, 121, 122, 123, 124, 125, 126, 129, 130, 131, 135, 137, 138, 140]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 143 schedule 6500 (start 34) gridOrder279 := runOrder279

theorem grid : Lift.gate 143 13 34 frame split 58613
    (Carrier.stop 143 schedule gridOrder279) = true := by decide +kernel

theorem entered : Lift.Entry rule 58613 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-30,-19,48,43⟩ 142 34 58613
    (Carrier.stop 143 schedule gridOrder279) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58613 ≤ 142 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58613 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 140 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 116, 119, 120, 121, 122, 123, 124, 125, 126, 129, 130, 131, 135, 137, 138, 140]

theorem transferred : RawEntry witness split 58613 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58613 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58613 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=58613) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58613+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=58613) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 142 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58613 frame ∧
      Highway (fun i => orbit v (58613+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=142) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order279
