import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder197 143 0xa00000000100000000000000100000100000000100200300000100000100000000000000000100000000000000100000000000000000000000100000000000100200300000100000000100200300400500600700800900a00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 2500
#last_grid gridOrder197 runOrder197

namespace Order197
def rule := Lift.literal 142 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 95, 97, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 124, 126, 130, 131, 133, 135, 136, 137, 138, 140, 141]
def split : Second.Split 9 := ⟨2,3,7,4,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xa00000000100000000000000100000100000000100200300000100000100000000000000000100000000000000100000000000000000000000100000000000100200300000100000000100200300400500600700800900a00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 143 schedule :=
  Lift.checked (k:=142) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 95, 97, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 124, 126, 130, 131, 133, 135, 136, 137, 138, 140, 141]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=142) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 95, 97, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 124, 126, 130, 131, 133, 135, 136, 137, 138, 140, 141]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 143 schedule 2500 (start 14) gridOrder197 := runOrder197

theorem grid : Lift.gate 143 13 14 frame split 23561
    (Carrier.stop 143 schedule gridOrder197) = true := by decide +kernel

theorem entered : Lift.Entry rule 23561 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,28,27⟩ 142 14 23561
    (Carrier.stop 143 schedule gridOrder197) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23561 ≤ 142 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23561 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 141 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 95, 97, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 124, 126, 130, 131, 133, 135, 136, 137, 138, 140, 141]

theorem transferred : RawEntry witness split 23561 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23561 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23561 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23561) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23561+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23561) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 142 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23561 frame ∧
      Highway (fun i => orbit v (23561+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=142) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order197
