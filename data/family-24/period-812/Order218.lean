import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder218 96 0xa00b00c00000000000000000000100000100200300400000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1219
#last_grid gridOrder218 runOrder218

namespace Order218
def rule := Lift.literal 95 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 85, 87, 88, 89, 90, 91, 92]
def split : Second.Split 9 := ⟨2,5,8,4,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00000000000000000000100000100200300400000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 96 schedule :=
  Lift.checked (k:=95) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 85, 87, 88, 89, 90, 91, 92]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=95) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 85, 87, 88, 89, 90, 91, 92]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 96 schedule 1219 (start 11) gridOrder218 := runOrder218

theorem grid : Lift.gate 96 13 11 frame split 12679
    (Carrier.stop 96 schedule gridOrder218) = true := by decide +kernel

theorem entered : Lift.Entry rule 12679 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 95 11 12679
    (Carrier.stop 96 schedule gridOrder218) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12679 ≤ 95 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 12679 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 92 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 85, 87, 88, 89, 90, 91, 92]

theorem transferred : RawEntry witness split 12679 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 12679 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 12679 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12679) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (12679+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12679) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 95 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12679 frame ∧
      Highway (fun i => orbit v (12679+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=95) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order218
