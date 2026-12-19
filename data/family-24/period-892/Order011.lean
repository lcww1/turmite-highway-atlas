import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder011 120 0xb00000000100000100000100000000000100200300000100000100200300400500600700800900000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1385
#last_grid gridOrder011 runOrder011

namespace Order011
def rule := Lift.literal 119 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 103, 105, 109, 110, 111, 113, 115, 117, 118]
def split : Second.Split 10 := ⟨7,7,10,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000000100000100000100000000000100200300000100000100200300400500600700800900000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 120 schedule :=
  Lift.checked (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 103, 105, 109, 110, 111, 113, 115, 117, 118]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 103, 105, 109, 110, 111, 113, 115, 117, 118]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 120 schedule 1385 (start 11) gridOrder011 := runOrder011

theorem grid : Lift.gate 120 13 11 frame split 14739
    (Carrier.stop 120 schedule gridOrder011) = true := by decide +kernel

theorem entered : Lift.Entry rule 14739 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,24⟩ 119 11 14739
    (Carrier.stop 120 schedule gridOrder011) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14739 ≤ 119 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14739 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 118 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 103, 105, 109, 110, 111, 113, 115, 117, 118]

theorem transferred : RawEntry witness split 14739 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14739 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14739 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14739) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14739+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14739) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 119 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14739 frame ∧
      Highway (fun i => orbit v (14739+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=119) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order011
