import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder178 151 0xb00c00000000100200300400000100200300400500600700000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 13 "" 16384 5754
#last_grid gridOrder178 runOrder178

namespace Order178
def rule := Lift.literal 150 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 147, 148]
def split : Second.Split 10 := ⟨6,1,8,1,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0xb00c00000000100200300400000100200300400500600700000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 147, 148]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=150) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 147, 148]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 5754 (start 13) gridOrder178 := runOrder178

theorem grid : Lift.gate 151 13 13 frame split 40301
    (Carrier.stop 151 schedule gridOrder178) = true := by decide +kernel

theorem entered : Lift.Entry rule 40301 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-17,27,41⟩ 150 13 40301
    (Carrier.stop 151 schedule gridOrder178) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40301 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40301 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 148 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 147, 148]

theorem transferred : RawEntry witness split 40301 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40301 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40301 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40301) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40301+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40301) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40301 frame ∧
      Highway (fun i => orbit v (40301+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order178
