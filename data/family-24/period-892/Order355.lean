import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder355 183 0xb00000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 31 "" 16384 5243
#last_grid gridOrder355 runOrder355

namespace Order355
def rule := Lift.literal 182 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 180, 181]
def split : Second.Split 10 := ⟨3,5,3,4,3,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,-15),.south⟩
def schedule := 0xb00000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 180, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=182) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 180, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 5243 (start 31) gridOrder355 := runOrder355

theorem grid : Lift.gate 183 13 31 frame split 51083
    (Carrier.stop 183 schedule gridOrder355) = true := by decide +kernel

theorem entered : Lift.Entry rule 51083 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-16,44,37⟩ 182 31 51083
    (Carrier.stop 183 schedule gridOrder355) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51083 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51083 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 180, 181]

theorem transferred : RawEntry witness split 51083 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51083 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51083 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=51083) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51083+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=51083) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51083 frame ∧
      Highway (fun i => orbit v (51083+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order355
