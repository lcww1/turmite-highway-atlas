import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder072 142 0xb00000100200000100200000100200300400000100200000100000100000000000100200300400000000000100200300000000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 15 "" 16384 2522
#last_grid gridOrder072 runOrder072

namespace Order072
def rule := Lift.literal 141 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 109, 113, 114, 115, 120, 121, 122, 124, 126, 129, 134, 137, 140]
def split : Second.Split 10 := ⟨0,6,6,7,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00000100200000100200000100200300400000100200000100000100000000000100200300400000000000100200300000000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 109, 113, 114, 115, 120, 121, 122, 124, 126, 129, 134, 137, 140]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 109, 113, 114, 115, 120, 121, 122, 124, 126, 129, 134, 137, 140]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 2522 (start 15) gridOrder072 := runOrder072

theorem grid : Lift.gate 142 13 15 frame split 20665
    (Carrier.stop 142 schedule gridOrder072) = true := by decide +kernel

theorem entered : Lift.Entry rule 20665 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-17,25,29⟩ 141 15 20665
    (Carrier.stop 142 schedule gridOrder072) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20665 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20665 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 140 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 109, 113, 114, 115, 120, 121, 122, 124, 126, 129, 134, 137, 140]

theorem transferred : RawEntry witness split 20665 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20665 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20665 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20665) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20665+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20665) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20665 frame ∧
      Highway (fun i => orbit v (20665+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order072
