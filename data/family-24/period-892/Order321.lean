import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder321 126 0xb00000000000000000100200300400000000100200000100200300000100000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 1523
#last_grid gridOrder321 runOrder321

namespace Order321
def rule := Lift.literal 125 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 114, 115, 120, 121, 122, 123, 124]
def split : Second.Split 10 := ⟨3,2,2,4,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00000000000000000100200300400000000100200000100200300000100000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 126 schedule :=
  Lift.checked (k:=125) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 114, 115, 120, 121, 122, 123, 124]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=125) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 114, 115, 120, 121, 122, 123, 124]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 126 schedule 1523 (start 14) gridOrder321 := runOrder321

theorem grid : Lift.gate 126 13 14 frame split 15991
    (Carrier.stop 126 schedule gridOrder321) = true := by decide +kernel

theorem entered : Lift.Entry rule 15991 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,22,24⟩ 125 14 15991
    (Carrier.stop 126 schedule gridOrder321) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15991 ≤ 125 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15991 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 124 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 114, 115, 120, 121, 122, 123, 124]

theorem transferred : RawEntry witness split 15991 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15991 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15991 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15991) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15991+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15991) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 125 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15991 frame ∧
      Highway (fun i => orbit v (15991+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=125) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order321
