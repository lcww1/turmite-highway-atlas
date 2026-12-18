import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder016 151 0xa00000000000000100000100200300400000000100200300400000100200000000100200000100000000100200000000100200300400000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 26 "" 16384 4944
#last_grid gridOrder016 runOrder016

namespace Order016
def rule := Lift.literal 150 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 129, 130, 133, 138, 139, 144, 146, 147, 148, 149]
def split : Second.Split 9 := ⟨0,1,6,6,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,21),.north⟩
def schedule := 0xa00000000000000100000100200300400000000100200300400000100200000000100200000100000000100200000000100200300400000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 129, 130, 133, 138, 139, 144, 146, 147, 148, 149]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=150) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 129, 130, 133, 138, 139, 144, 146, 147, 148, 149]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 4944 (start 26) gridOrder016 := runOrder016

theorem grid : Lift.gate 151 13 26 frame split 37991
    (Carrier.stop 151 schedule gridOrder016) = true := by decide +kernel

theorem entered : Lift.Entry rule 37991 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-13,37,36⟩ 150 26 37991
    (Carrier.stop 151 schedule gridOrder016) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37991 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37991 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 149 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 129, 130, 133, 138, 139, 144, 146, 147, 148, 149]

theorem transferred : RawEntry witness split 37991 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37991 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37991 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37991) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37991+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37991) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37991 frame ∧
      Highway (fun i => orbit v (37991+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order016
