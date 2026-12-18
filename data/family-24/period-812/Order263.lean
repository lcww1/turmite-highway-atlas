import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder263 151 0xa00b00c00d00e00000000000100000100200000100000100200000100200000000000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 5166
#last_grid gridOrder263 runOrder263

namespace Order263
def rule := Lift.literal 150 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 141, 143, 144, 145]
def split : Second.Split 9 := ⟨3,5,6,3,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00c00d00e00000000000100000100200000100000100200000100200000000000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 141, 143, 144, 145]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=150) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 141, 143, 144, 145]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 5166 (start 21) gridOrder263 := runOrder263

theorem grid : Lift.gate 151 26 21 frame split 44015
    (Carrier.stop 151 schedule gridOrder263) = true := by decide +kernel

theorem entered : Lift.Entry rule 44015 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,41,38⟩ 150 21 44015
    (Carrier.stop 151 schedule gridOrder263) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44015 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44015 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 145 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 141, 143, 144, 145]

theorem transferred : RawEntry witness split 44015 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44015 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44015 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=44015) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44015+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=44015) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44015 frame ∧
      Highway (fun i => orbit v (44015+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order263
