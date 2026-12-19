import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder323 148 0xb00c00d00000100000100200300000100200300000100000100200000100200300400000100000000100200000100000000100200000100200300000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 3854
#last_grid gridOrder323 runOrder323

namespace Order323
def rule := Lift.literal 147 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 112, 115, 116, 118, 121, 122, 124, 129, 132, 134, 138, 142, 144]
def split : Second.Split 10 := ⟨4,6,6,3,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xb00c00d00000100000100200300000100200300000100000100200000100200300400000100000000100200000100000000100200000100200300000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 112, 115, 116, 118, 121, 122, 124, 129, 132, 134, 138, 142, 144]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 112, 115, 116, 118, 121, 122, 124, 129, 132, 134, 138, 142, 144]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 3854 (start 16) gridOrder323 := runOrder323

theorem grid : Lift.gate 148 14 16 frame split 30713
    (Carrier.stop 148 schedule gridOrder323) = true := by decide +kernel

theorem entered : Lift.Entry rule 30713 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,31,32⟩ 147 16 30713
    (Carrier.stop 148 schedule gridOrder323) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30713 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30713 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 144 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 112, 115, 116, 118, 121, 122, 124, 129, 132, 134, 138, 142, 144]

theorem transferred : RawEntry witness split 30713 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30713 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30713 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=30713) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30713+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=30713) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30713 frame ∧
      Highway (fun i => orbit v (30713+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order323
