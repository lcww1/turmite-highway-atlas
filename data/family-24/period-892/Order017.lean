import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder017 148 0xb00000100000000000100200300400500000000000000000000100000100200000100200000100000000000100200000000100200000100200300400000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5016
#last_grid gridOrder017 runOrder017

namespace Order017
def rule := Lift.literal 147 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 112, 115, 116, 119, 120, 121, 123, 126, 129, 131, 132, 133, 134, 135, 136, 142, 143, 144, 146]
def split : Second.Split 10 := ⟨0,1,6,7,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00000100000000000100200300400500000000000000000000100000100200000100200000100000000000100200000000100200000100200300400000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 112, 115, 116, 119, 120, 121, 123, 126, 129, 131, 132, 133, 134, 135, 136, 142, 143, 144, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 112, 115, 116, 119, 120, 121, 123, 126, 129, 131, 132, 133, 134, 135, 136, 142, 143, 144, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 5016 (start 21) gridOrder017 := runOrder017

theorem grid : Lift.gate 148 13 21 frame split 36677
    (Carrier.stop 148 schedule gridOrder017) = true := by decide +kernel

theorem entered : Lift.Entry rule 36677 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,35,37⟩ 147 21 36677
    (Carrier.stop 148 schedule gridOrder017) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36677 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36677 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 112, 115, 116, 119, 120, 121, 123, 126, 129, 131, 132, 133, 134, 135, 136, 142, 143, 144, 146]

theorem transferred : RawEntry witness split 36677 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36677 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36677 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36677) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36677+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36677) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36677 frame ∧
      Highway (fun i => orbit v (36677+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order017
