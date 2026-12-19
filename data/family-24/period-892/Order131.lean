import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder131 167 0xb00000000000100000100000000000000100000100000000100200000100000100200300000100200300400500600700000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400000000100200300000100200000000100200300000000000100000100200000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 3695
#last_grid gridOrder131 runOrder131

namespace Order131
def rule := Lift.literal 166 [10, 22, 34, 46, 58, 69, 70, 73, 76, 78, 79, 80, 84, 85, 88, 92, 93, 98, 110, 122, 134, 142, 146, 148, 151, 152, 154, 156, 157, 158, 159, 161, 163, 164, 165]
def split : Second.Split 10 := ⟨1,2,10,6,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00000000000100000100000000000000100000100000000100200000100000100200300000100200300400500600700000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400000000100200300000100200000000100200300000000000100000100200000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 76, 78, 79, 80, 84, 85, 88, 92, 93, 98, 110, 122, 134, 142, 146, 148, 151, 152, 154, 156, 157, 158, 159, 161, 163, 164, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=166) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 76, 78, 79, 80, 84, 85, 88, 92, 93, 98, 110, 122, 134, 142, 146, 148, 151, 152, 154, 156, 157, 158, 159, 161, 163, 164, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 3695 (start 14) gridOrder131 := runOrder131

theorem grid : Lift.gate 167 13 14 frame split 32935
    (Carrier.stop 167 schedule gridOrder131) = true := by decide +kernel

theorem entered : Lift.Entry rule 32935 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-20,29,34⟩ 166 14 32935
    (Carrier.stop 167 schedule gridOrder131) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32935 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32935 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [10, 22, 34, 46, 58, 69, 70, 73, 76, 78, 79, 80, 84, 85, 88, 92, 93, 98, 110, 122, 134, 142, 146, 148, 151, 152, 154, 156, 157, 158, 159, 161, 163, 164, 165]

theorem transferred : RawEntry witness split 32935 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32935 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32935 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32935) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32935+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32935) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32935 frame ∧
      Highway (fun i => orbit v (32935+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order131
