import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder134 171 0xb00c00000100000000100000100200300400500600000000000000000000100000100000000000100000000000100000100200300400000100200300400500000000000000000000100200000000100200300000100000100000100200300400000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 24 "" 16384 8202
#last_grid gridOrder134 runOrder134

namespace Order134
def rule := Lift.literal 170 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 141, 142, 143, 145, 146, 147, 149, 151, 152, 153, 154, 155, 156, 163, 165, 166, 168]
def split : Second.Split 10 := ⟨6,5,8,1,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xb00c00000100000000100000100200300400500600000000000000000000100000100000000000100000000000100000100200300400000100200300400500000000000000000000100200000000100200300000100000100000100200300400000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 141, 142, 143, 145, 146, 147, 149, 151, 152, 153, 154, 155, 156, 163, 165, 166, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 141, 142, 143, 145, 146, 147, 149, 151, 152, 153, 154, 155, 156, 163, 165, 166, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 8202 (start 24) gridOrder134 := runOrder134

theorem grid : Lift.gate 171 21 24 frame split 65681
    (Carrier.stop 171 schedule gridOrder134) = true := by decide +kernel

theorem entered : Lift.Entry rule 65681 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-27,43,52⟩ 170 24 65681
    (Carrier.stop 171 schedule gridOrder134) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65681 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65681 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 141, 142, 143, 145, 146, 147, 149, 151, 152, 153, 154, 155, 156, 163, 165, 166, 168]

theorem transferred : RawEntry witness split 65681 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65681 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65681 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=65681) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65681+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=65681) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65681 frame ∧
      Highway (fun i => orbit v (65681+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order134
