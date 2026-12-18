import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder174 124 0xa00b00000100000000100000100200000000100200000100000100000100200000000000000000100000100200000100200000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 2294
#last_grid gridOrder174 runOrder174

namespace Order174
def rule := Lift.literal 123 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 107, 109, 112, 113, 116, 118, 119, 121]
def split : Second.Split 9 := ⟨4,6,5,2,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00000100000000100000100200000000100200000100000100000100200000000000000000100000100200000100200000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 107, 109, 112, 113, 116, 118, 119, 121]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=123) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 107, 109, 112, 113, 116, 118, 119, 121]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 2294 (start 12) gridOrder174 := runOrder174

theorem grid : Lift.gate 124 13 12 frame split 19773
    (Carrier.stop 124 schedule gridOrder174) = true := by decide +kernel

theorem entered : Lift.Entry rule 19773 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,23,32⟩ 123 12 19773
    (Carrier.stop 124 schedule gridOrder174) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19773 ≤ 123 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19773 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 121 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 101, 102, 105, 107, 109, 112, 113, 116, 118, 119, 121]

theorem transferred : RawEntry witness split 19773 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19773 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19773 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19773) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19773+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19773) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 123 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19773 frame ∧
      Highway (fun i => orbit v (19773+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=123) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order174
