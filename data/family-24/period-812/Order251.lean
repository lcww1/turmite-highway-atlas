import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder251 117 0xa00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000100000000100000100200000100200000100200000100200000100000000100000100200300000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 18 "" 16384 2627
#last_grid gridOrder251 runOrder251

namespace Order251
def rule := Lift.literal 116 [9, 20, 31, 42, 53, 64, 68, 70, 71, 73, 76, 79, 82, 85, 87, 88, 90, 91, 103, 115]
def split : Second.Split 9 := ⟨3,6,8,3,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,19),.west⟩
def schedule := 0xa00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000100000000100000100200000100200000100200000100200000100000000100000100200300000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 117 schedule :=
  Lift.checked (k:=116) (rs:=[9, 20, 31, 42, 53, 64, 68, 70, 71, 73, 76, 79, 82, 85, 87, 88, 90, 91, 103, 115]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=116) (rs:=[9, 20, 31, 42, 53, 64, 68, 70, 71, 73, 76, 79, 82, 85, 87, 88, 90, 91, 103, 115]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 117 schedule 2627 (start 18) gridOrder251 := runOrder251

theorem grid : Lift.gate 117 15 18 frame split 28722
    (Carrier.stop 117 schedule gridOrder251) = true := by decide +kernel

theorem entered : Lift.Entry rule 28722 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-20,33,43⟩ 116 18 28722
    (Carrier.stop 117 schedule gridOrder251) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28722 ≤ 116 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28722 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [9, 20, 31, 42, 53, 64, 68, 70, 71, 73, 76, 79, 82, 85, 87, 88, 90, 91, 103]

theorem transferred : RawEntry witness split 28722 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28722 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28722 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=28722) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28722+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=28722) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 116 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28722 frame ∧
      Highway (fun i => orbit v (28722+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=116) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order251
