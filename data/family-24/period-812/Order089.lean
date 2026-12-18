import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder089 121 0xa00000100000100200300400500000100200300400500600700000100200300400500600700800900000000100200000100000000100000000000000000100000100000100200000000100000000100200000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2014
#last_grid gridOrder089 runOrder089

namespace Order089
def rule := Lift.literal 120 [9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 72, 73, 76, 78, 80, 81, 82, 83, 84, 86, 87, 89, 92, 93, 103, 111, 117, 119]
def split : Second.Split 9 := ⟨5,7,0,1,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,3),.north⟩
def schedule := 0xa00000100000100200300400500000100200300400500600700000100200300400500600700800900000000100200000100000000100000000000000000100000100000100200000000100000000100200000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 121 schedule :=
  Lift.checked (k:=120) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 72, 73, 76, 78, 80, 81, 82, 83, 84, 86, 87, 89, 92, 93, 103, 111, 117, 119]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=120) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 72, 73, 76, 78, 80, 81, 82, 83, 84, 86, 87, 89, 92, 93, 103, 111, 117, 119]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 121 schedule 2014 (start 13) gridOrder089 := runOrder089

theorem grid : Lift.gate 121 19 13 frame split 19271
    (Carrier.stop 121 schedule gridOrder089) = true := by decide +kernel

theorem entered : Lift.Entry rule 19271 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-20,27,31⟩ 120 13 19271
    (Carrier.stop 121 schedule gridOrder089) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19271 ≤ 120 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19271 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 119 [9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 72, 73, 76, 78, 80, 81, 82, 83, 84, 86, 87, 89, 92, 93, 103, 111, 117, 119]

theorem transferred : RawEntry witness split 19271 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19271 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19271 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19271) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19271+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19271) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 120 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19271 frame ∧
      Highway (fun i => orbit v (19271+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=120) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order089
