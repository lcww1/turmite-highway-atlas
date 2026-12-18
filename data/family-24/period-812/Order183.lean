import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder183 167 0xa00000100000100000100200000100200000100200300000100200000000000000100000100000000100200000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 24 "" 16384 9165
#last_grid gridOrder183 runOrder183

namespace Order183
def rule := Lift.literal 166 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 145, 146, 147, 148, 151, 155, 158, 161, 163, 165]
def split : Second.Split 9 := ⟨4,5,6,2,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,12),.north⟩
def schedule := 0xa00000100000100000100200000100200000100200300000100200000000000000100000100000000100200000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 145, 146, 147, 148, 151, 155, 158, 161, 163, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=166) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 145, 146, 147, 148, 151, 155, 158, 161, 163, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 9165 (start 24) gridOrder183 := runOrder183

theorem grid : Lift.gate 167 23 24 frame split 63861
    (Carrier.stop 167 schedule gridOrder183) = true := by decide +kernel

theorem entered : Lift.Entry rule 63861 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-21,47,45⟩ 166 24 63861
    (Carrier.stop 167 schedule gridOrder183) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63861 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63861 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 136, 137, 140, 141, 143, 145, 146, 147, 148, 151, 155, 158, 161, 163, 165]

theorem transferred : RawEntry witness split 63861 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63861 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63861 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=63861) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63861+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=63861) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63861 frame ∧
      Highway (fun i => orbit v (63861+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order183
