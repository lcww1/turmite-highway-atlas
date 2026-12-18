import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder122 125 0xa00000100000000100200000100000000000100200300000000000100000100000000100200000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 2562
#last_grid gridOrder122 runOrder122

namespace Order122
def rule := Lift.literal 124 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 105, 107, 108, 109, 113, 114, 115, 117, 120, 121, 123]
def split : Second.Split 9 := ⟨5,3,7,1,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xa00000100000000100200000100000000000100200300000000000100000100000000100200000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 125 schedule :=
  Lift.checked (k:=124) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 105, 107, 108, 109, 113, 114, 115, 117, 120, 121, 123]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=124) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 105, 107, 108, 109, 113, 114, 115, 117, 120, 121, 123]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 125 schedule 2562 (start 14) gridOrder122 := runOrder122

theorem grid : Lift.gate 125 13 14 frame split 24649
    (Carrier.stop 125 schedule gridOrder122) = true := by decide +kernel

theorem entered : Lift.Entry rule 24649 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,30,29⟩ 124 14 24649
    (Carrier.stop 125 schedule gridOrder122) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24649 ≤ 124 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24649 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 123 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 105, 107, 108, 109, 113, 114, 115, 117, 120, 121, 123]

theorem transferred : RawEntry witness split 24649 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24649 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24649 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24649) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24649+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24649) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 124 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24649 frame ∧
      Highway (fun i => orbit v (24649+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=124) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order122
