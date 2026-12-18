import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder056 151 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100200300400500600000100000100000000100200000000000100200300000000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 25 "" 16384 6520
#last_grid gridOrder056 runOrder056

namespace Order056
def rule := Lift.literal 150 [9, 20, 31, 42, 53, 65, 67, 68, 70, 71, 75, 76, 77, 80, 81, 83, 85, 92, 93, 103, 114, 125, 136, 147]
def split : Second.Split 9 := ⟨6,2,3,0,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,1),.north⟩
def schedule := 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100200300400500600000100000100000000100200000000000100200300000000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[9, 20, 31, 42, 53, 65, 67, 68, 70, 71, 75, 76, 77, 80, 81, 83, 85, 92, 93, 103, 114, 125, 136, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=150) (rs:=[9, 20, 31, 42, 53, 65, 67, 68, 70, 71, 75, 76, 77, 80, 81, 83, 85, 92, 93, 103, 114, 125, 136, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 6520 (start 25) gridOrder056 := runOrder056

theorem grid : Lift.gate 151 35 25 frame split 51959
    (Carrier.stop 151 schedule gridOrder056) = true := by decide +kernel

theorem entered : Lift.Entry rule 51959 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-23,41,48⟩ 150 25 51959
    (Carrier.stop 151 schedule gridOrder056) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51959 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51959 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 65, 67, 68, 70, 71, 75, 76, 77, 80, 81, 83, 85, 92, 93]

theorem transferred : RawEntry witness split 51959 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51959 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51959 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=51959) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51959+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=51959) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51959 frame ∧
      Highway (fun i => orbit v (51959+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order056
