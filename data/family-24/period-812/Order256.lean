import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder256 141 0xa00b00000100000000100000000000100200300000000000000100000100200300400500600700000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 4777
#last_grid gridOrder256 runOrder256

namespace Order256
def rule := Lift.literal 140 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 122, 124, 125, 126, 127, 131, 132, 133, 135, 136, 138]
def split : Second.Split 9 := ⟨3,6,3,3,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xa00b00000100000000100000000000100200300000000000000100000100200300400500600700000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 141 schedule :=
  Lift.checked (k:=140) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 122, 124, 125, 126, 127, 131, 132, 133, 135, 136, 138]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=140) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 122, 124, 125, 126, 127, 131, 132, 133, 135, 136, 138]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 141 schedule 4777 (start 21) gridOrder256 := runOrder256

theorem grid : Lift.gate 141 27 21 frame split 41793
    (Carrier.stop 141 schedule gridOrder256) = true := by decide +kernel

theorem entered : Lift.Entry rule 41793 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,40,38⟩ 140 21 41793
    (Carrier.stop 141 schedule gridOrder256) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41793 ≤ 140 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41793 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 138 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 122, 124, 125, 126, 127, 131, 132, 133, 135, 136, 138]

theorem transferred : RawEntry witness split 41793 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41793 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41793 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=41793) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41793+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=41793) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 140 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41793 frame ∧
      Highway (fun i => orbit v (41793+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=140) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order256
