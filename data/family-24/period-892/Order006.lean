import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder006 138 0xb00000000000000000000100200300400000000100200000100000000100200000100000000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3328
#last_grid gridOrder006 runOrder006

namespace Order006
def rule := Lift.literal 137 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 125, 126, 131, 132, 133, 134, 135, 136]
def split : Second.Split 10 := ⟨0,0,6,7,8,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00000000000000000000100200300400000000100200000100000000100200000100000000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 138 schedule :=
  Lift.checked (k:=137) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 125, 126, 131, 132, 133, 134, 135, 136]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=137) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 125, 126, 131, 132, 133, 134, 135, 136]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 138 schedule 3328 (start 21) gridOrder006 := runOrder006

theorem grid : Lift.gate 138 15 21 frame split 32101
    (Carrier.stop 138 schedule gridOrder006) = true := by decide +kernel

theorem entered : Lift.Entry rule 32101 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,37,34⟩ 137 21 32101
    (Carrier.stop 138 schedule gridOrder006) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32101 ≤ 137 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32101 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 136 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 125, 126, 131, 132, 133, 134, 135, 136]

theorem transferred : RawEntry witness split 32101 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32101 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32101 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32101) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32101+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32101) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 137 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32101 frame ∧
      Highway (fun i => orbit v (32101+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=137) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order006
