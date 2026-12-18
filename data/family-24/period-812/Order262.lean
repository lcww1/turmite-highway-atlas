import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder262 124 0xa00b00c00000100200300400000100200000100000000100200300400500000100200300400500600700800900a00000000100000000000000000100000000100200300000100200000100200300400500000000000000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 2547
#last_grid gridOrder262 runOrder262

namespace Order262
def rule := Lift.literal 123 [9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 69, 75, 78, 82, 83, 85, 86, 87, 88, 89, 91, 92, 103, 109, 110, 112, 115, 120]
def split : Second.Split 9 := ⟨3,2,2,3,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00b00c00000100200300400000100200000100000000100200300400500000100200300400500600700800900a00000000100000000000000000100000000100200300000100200000100200300400500000000000000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 69, 75, 78, 82, 83, 85, 86, 87, 88, 89, 91, 92, 103, 109, 110, 112, 115, 120]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=123) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 69, 75, 78, 82, 83, 85, 86, 87, 88, 89, 91, 92, 103, 109, 110, 112, 115, 120]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 2547 (start 14) gridOrder262 := runOrder262

theorem grid : Lift.gate 124 13 14 frame split 24127
    (Carrier.stop 124 schedule gridOrder262) = true := by decide +kernel

theorem entered : Lift.Entry rule 24127 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,29,29⟩ 123 14 24127
    (Carrier.stop 124 schedule gridOrder262) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24127 ≤ 123 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24127 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 120 [9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 69, 75, 78, 82, 83, 85, 86, 87, 88, 89, 91, 92, 103, 109, 110, 112, 115, 120]

theorem transferred : RawEntry witness split 24127 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24127 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24127 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24127) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24127+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24127) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 123 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24127 frame ∧
      Highway (fun i => orbit v (24127+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=123) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order262
