import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder066 123 0xb00c00000100200000000100200300000000100000000000100200300400500600700800000000100000000100200000100000100000000100000100200300000000000100200300000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 2185
#last_grid gridOrder066 runOrder066

namespace Order066
def rule := Lift.literal 122 [10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 107, 108, 109, 111, 112, 116, 117, 120]
def split : Second.Split 10 := ⟨7,2,10,0,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00c00000100200000000100200300000000100000000000100200300400500600700800000000100000000100200000100000100000000100000100200300000000000100200300000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 123 schedule :=
  Lift.checked (k:=122) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 107, 108, 109, 111, 112, 116, 117, 120]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=122) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 107, 108, 109, 111, 112, 116, 117, 120]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 123 schedule 2185 (start 14) gridOrder066 := runOrder066

theorem grid : Lift.gate 123 14 14 frame split 21123
    (Carrier.stop 123 schedule gridOrder066) = true := by decide +kernel

theorem entered : Lift.Entry rule 21123 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,26,28⟩ 122 14 21123
    (Carrier.stop 123 schedule gridOrder066) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21123 ≤ 122 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21123 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 120 [10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 107, 108, 109, 111, 112, 116, 117, 120]

theorem transferred : RawEntry witness split 21123 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21123 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21123 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21123) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21123+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21123) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 122 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21123 frame ∧
      Highway (fun i => orbit v (21123+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=122) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order066
