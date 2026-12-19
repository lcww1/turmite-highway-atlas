import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder093 125 0xb00000100000100200300400500600000100200300000100000000100000000100200300400000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 3692
#last_grid gridOrder093 runOrder093

namespace Order093
def rule := Lift.literal 124 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 104, 105, 107, 108, 110, 114, 121, 123]
def split : Second.Split 10 := ⟨0,8,5,7,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xb00000100000100200300400500600000100200300000100000000100000000100200300400000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 125 schedule :=
  Lift.checked (k:=124) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 104, 105, 107, 108, 110, 114, 121, 123]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=124) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 104, 105, 107, 108, 110, 114, 121, 123]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 125 schedule 3692 (start 19) gridOrder093 := runOrder093

theorem grid : Lift.gate 125 17 19 frame split 30656
    (Carrier.stop 125 schedule gridOrder093) = true := by decide +kernel

theorem entered : Lift.Entry rule 30656 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-13,30,33⟩ 124 19 30656
    (Carrier.stop 125 schedule gridOrder093) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30656 ≤ 124 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30656 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 123 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 104, 105, 107, 108, 110, 114, 121, 123]

theorem transferred : RawEntry witness split 30656 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30656 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30656 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=30656) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30656+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=30656) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 124 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30656 frame ∧
      Highway (fun i => orbit v (30656+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=124) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order093
