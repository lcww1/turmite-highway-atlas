import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder053 152 0xa00000100000000000000000100200000100000100000000100000100000100000100000000000100000000100200000000100200300400000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 26 "" 16384 4703
#last_grid gridOrder053 runOrder053

namespace Order053
def rule := Lift.literal 151 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 127, 128, 130, 132, 134, 136, 137, 139, 141, 144, 145, 146, 147, 148, 150]
def split : Second.Split 9 := ⟨0,5,3,6,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,20),.north⟩
def schedule := 0xa00000100000000000000000100200000100000100000000100000100000100000100000000000100000000100200000000100200300400000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 127, 128, 130, 132, 134, 136, 137, 139, 141, 144, 145, 146, 147, 148, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=151) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 127, 128, 130, 132, 134, 136, 137, 139, 141, 144, 145, 146, 147, 148, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 4703 (start 26) gridOrder053 := runOrder053

theorem grid : Lift.gate 152 13 26 frame split 33529
    (Carrier.stop 152 schedule gridOrder053) = true := by decide +kernel

theorem entered : Lift.Entry rule 33529 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-12,33,34⟩ 151 26 33529
    (Carrier.stop 152 schedule gridOrder053) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33529 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33529 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 127, 128, 130, 132, 134, 136, 137, 139, 141, 144, 145, 146, 147, 148, 150]

theorem transferred : RawEntry witness split 33529 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33529 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33529 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=33529) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33529+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=33529) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33529 frame ∧
      Highway (fun i => orbit v (33529+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order053
