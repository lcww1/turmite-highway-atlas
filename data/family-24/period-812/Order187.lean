import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder187 121 0xa00b00c00000000100200300400000000100200300400500600000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 2839
#last_grid gridOrder187 runOrder187

namespace Order187
def rule := Lift.literal 120 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 116, 117]
def split : Second.Split 9 := ⟨4,5,2,2,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0xa00b00c00000000100200300400000000100200300400500600000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 121 schedule :=
  Lift.checked (k:=120) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 116, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=120) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 116, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 121 schedule 2839 (start 19) gridOrder187 := runOrder187

theorem grid : Lift.gate 121 13 19 frame split 23687
    (Carrier.stop 121 schedule gridOrder187) = true := by decide +kernel

theorem entered : Lift.Entry rule 23687 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-14,26,30⟩ 120 19 23687
    (Carrier.stop 121 schedule gridOrder187) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23687 ≤ 120 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23687 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 117 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 116, 117]

theorem transferred : RawEntry witness split 23687 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23687 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23687 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23687) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23687+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23687) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 120 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23687 frame ∧
      Highway (fun i => orbit v (23687+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=120) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order187
