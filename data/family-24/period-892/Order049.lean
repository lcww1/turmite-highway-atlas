import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder049 178 0xb00000100200300400500600700000100000100200300000000100000000100000100000100000100200000000100200000100200000000000100200000000100200300000100200000100200000100000100000000000100000000100000000100000000100200000000000100200000000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 28 "" 16384 14504
#last_grid gridOrder049 runOrder049

namespace Order049
def rule := Lift.literal 177 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 103, 106, 107, 108, 111, 112, 114, 115, 117, 118, 120, 121, 122, 124, 126, 129, 132, 136, 137, 140, 141, 142, 145, 148, 149, 152, 154, 156, 158, 159, 161, 162, 166, 168, 176]
def split : Second.Split 10 := ⟨0,4,5,7,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,16),.west⟩
def schedule := 0xb00000100200300400500600700000100000100200300000000100000000100000100000100000100200000000100200000100200000000000100200000000100200300000100200000100200000100000100000000000100000000100000000100000000100200000000000100200000000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 103, 106, 107, 108, 111, 112, 114, 115, 117, 118, 120, 121, 122, 124, 126, 129, 132, 136, 137, 140, 141, 142, 145, 148, 149, 152, 154, 156, 158, 159, 161, 162, 166, 168, 176]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=177) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 103, 106, 107, 108, 111, 112, 114, 115, 117, 118, 120, 121, 122, 124, 126, 129, 132, 136, 137, 140, 141, 142, 145, 148, 149, 152, 154, 156, 158, 159, 161, 162, 166, 168, 176]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 14504 (start 28) gridOrder049 := runOrder049

theorem grid : Lift.gate 178 19 28 frame split 86516
    (Carrier.stop 178 schedule gridOrder049) = true := by decide +kernel

theorem entered : Lift.Entry rule 86516 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-19,49,43⟩ 177 28 86516
    (Carrier.stop 178 schedule gridOrder049) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86516 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86516 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 176 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 103, 106, 107, 108, 111, 112, 114, 115, 117, 118, 120, 121, 122, 124, 126, 129, 132, 136, 137, 140, 141, 142, 145, 148, 149, 152, 154, 156, 158, 159, 161, 162, 166, 168, 176]

theorem transferred : RawEntry witness split 86516 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86516 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86516 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=86516) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86516+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=86516) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86516 frame ∧
      Highway (fun i => orbit v (86516+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order049
