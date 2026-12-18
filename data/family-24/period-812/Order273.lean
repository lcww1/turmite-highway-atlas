import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder273 150 0xa00000000100000000000100000000000100200300000000100200300000000000100200300000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 5057
#last_grid gridOrder273 runOrder273

namespace Order273
def rule := Lift.literal 149 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 128, 129, 130, 134, 135, 139, 140, 141, 143, 144, 145, 147, 148]
def split : Second.Split 9 := ⟨3,3,3,3,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xa00000000100000000000100000000000100200300000000100200300000000000100200300000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 128, 129, 130, 134, 135, 139, 140, 141, 143, 144, 145, 147, 148]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=149) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 128, 129, 130, 134, 135, 139, 140, 141, 143, 144, 145, 147, 148]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 5057 (start 21) gridOrder273 := runOrder273

theorem grid : Lift.gate 150 27 21 frame split 43333
    (Carrier.stop 150 schedule gridOrder273) = true := by decide +kernel

theorem entered : Lift.Entry rule 43333 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,40,38⟩ 149 21 43333
    (Carrier.stop 150 schedule gridOrder273) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43333 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43333 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 148 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 128, 129, 130, 134, 135, 139, 140, 141, 143, 144, 145, 147, 148]

theorem transferred : RawEntry witness split 43333 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43333 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43333 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=43333) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43333+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=43333) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43333 frame ∧
      Highway (fun i => orbit v (43333+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order273
