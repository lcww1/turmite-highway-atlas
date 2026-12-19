import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder033 119 0xb00000000100000000100000000100200300400500600700800900a00b00000000100000000100200000100000100000000100000100200300000000000100200300000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 2339
#last_grid gridOrder033 runOrder033

namespace Order033
def rule := Lift.literal 118 [10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 110, 111, 113, 114, 116, 117]
def split : Second.Split 10 := ⟨7,5,10,0,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00000000100000000100000000100200300400500600700800900a00b00000000100000000100200000100000100000000100000100200300000000000100200300000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 119 schedule :=
  Lift.checked (k:=118) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 110, 111, 113, 114, 116, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=118) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 110, 111, 113, 114, 116, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 119 schedule 2339 (start 14) gridOrder033 := runOrder033

theorem grid : Lift.gate 119 14 14 frame split 23367
    (Carrier.stop 119 schedule gridOrder033) = true := by decide +kernel

theorem entered : Lift.Entry rule 23367 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,27,29⟩ 118 14 23367
    (Carrier.stop 119 schedule gridOrder033) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23367 ≤ 118 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23367 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 117 [10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 110, 111, 113, 114, 116, 117]

theorem transferred : RawEntry witness split 23367 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23367 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23367 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23367) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23367+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23367) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 118 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23367 frame ∧
      Highway (fun i => orbit v (23367+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=118) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order033
