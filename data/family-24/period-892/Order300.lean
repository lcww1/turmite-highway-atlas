import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder300 149 0xb00000100000100000000000000000000000000100000100000100000000100200300400000000100200000000000000000000100200300000000100200000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5271
#last_grid gridOrder300 runOrder300

namespace Order300
def rule := Lift.literal 148 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 129, 130, 132, 134, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147]
def split : Second.Split 10 := ⟨3,0,3,4,8,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xb00000100000100000000000000000000000000100000100000100000000100200300400000000100200000000000000000000100200300000000100200000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 149 schedule :=
  Lift.checked (k:=148) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 129, 130, 132, 134, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=148) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 129, 130, 132, 134, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 149 schedule 5271 (start 21) gridOrder300 := runOrder300

theorem grid : Lift.gate 149 13 21 frame split 37879
    (Carrier.stop 149 schedule gridOrder300) = true := by decide +kernel

theorem entered : Lift.Entry rule 37879 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,33,35⟩ 148 21 37879
    (Carrier.stop 149 schedule gridOrder300) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37879 ≤ 148 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37879 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 147 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 129, 130, 132, 134, 136, 137, 138, 139, 140, 141, 142, 143, 145, 147]

theorem transferred : RawEntry witness split 37879 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37879 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37879 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37879) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37879+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37879) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 148 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37879 frame ∧
      Highway (fun i => orbit v (37879+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=148) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order300
