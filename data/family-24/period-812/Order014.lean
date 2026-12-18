import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder014 148 0xa00000000000100200000100200300000100200000100200300400000100200300400000000100000100200000100000000100200300400000100200300400500600000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 3987
#last_grid gridOrder014 runOrder014

namespace Order014
def rule := Lift.literal 147 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 115, 116, 118, 121, 123, 124, 129, 134, 137, 141, 144, 145, 146]
def split : Second.Split 9 := ⟨0,1,4,6,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xa00000000000100200000100200300000100200000100200300400000100200300400000000100000100200000100000000100200300400000100200300400500600000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 115, 116, 118, 121, 123, 124, 129, 134, 137, 141, 144, 145, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=147) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 115, 116, 118, 121, 123, 124, 129, 134, 137, 141, 144, 145, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 3987 (start 19) gridOrder014 := runOrder014

theorem grid : Lift.gate 148 13 19 frame split 32591
    (Carrier.stop 148 schedule gridOrder014) = true := by decide +kernel

theorem entered : Lift.Entry rule 32591 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,31,37⟩ 147 19 32591
    (Carrier.stop 148 schedule gridOrder014) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32591 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32591 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 110, 115, 116, 118, 121, 123, 124, 129, 134, 137, 141, 144, 145, 146]

theorem transferred : RawEntry witness split 32591 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32591 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32591 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=32591) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32591+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=32591) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32591 frame ∧
      Highway (fun i => orbit v (32591+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order014
