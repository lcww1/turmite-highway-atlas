import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder330 124 0xb00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000000100200300000000100200300400000100200000100200300400000000100200300000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1323
#last_grid gridOrder330 runOrder330

namespace Order330
def rule := Lift.literal 123 [10, 22, 34, 46, 58, 69, 70, 72, 76, 77, 82, 85, 90, 91, 95, 96, 99, 110, 122]
def split : Second.Split 10 := ⟨4,5,10,3,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200000000100200300000000100200300400000100200000100200300400000000100200300000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 76, 77, 82, 85, 90, 91, 95, 96, 99, 110, 122]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=123) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 76, 77, 82, 85, 90, 91, 95, 96, 99, 110, 122]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 1323 (start 11) gridOrder330 := runOrder330

theorem grid : Lift.gate 124 13 11 frame split 14863
    (Carrier.stop 124 schedule gridOrder330) = true := by decide +kernel

theorem entered : Lift.Entry rule 14863 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,26⟩ 123 11 14863
    (Carrier.stop 124 schedule gridOrder330) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14863 ≤ 123 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14863 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 72, 76, 77, 82, 85, 90, 91, 95, 96, 99]

theorem transferred : RawEntry witness split 14863 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14863 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14863 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14863) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14863+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14863) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 123 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14863 frame ∧
      Highway (fun i => orbit v (14863+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=123) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order330
