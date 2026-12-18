import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder006 162 0xa00b00000000000000000100000100000100200300000100000000100000000000000100200000000100000100200300000100200300400000000100000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 7716
#last_grid gridOrder006 runOrder006

namespace Order006
def rule := Lift.literal 161 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 121, 123, 124, 129, 133, 135, 136, 139, 140, 141, 142, 144, 145, 147, 151, 153, 155, 156, 157, 158, 159]
def split : Second.Split 9 := ⟨0,0,6,6,7,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00000000000000000100000100000100200300000100000000100000000000000100200000000100000100200300000100200300400000000100000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 121, 123, 124, 129, 133, 135, 136, 139, 140, 141, 142, 144, 145, 147, 151, 153, 155, 156, 157, 158, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=161) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 121, 123, 124, 129, 133, 135, 136, 139, 140, 141, 142, 144, 145, 147, 151, 153, 155, 156, 157, 158, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 7716 (start 22) gridOrder006 := runOrder006

theorem grid : Lift.gate 162 28 22 frame split 61283
    (Carrier.stop 162 schedule gridOrder006) = true := by decide +kernel

theorem entered : Lift.Entry rule 61283 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,42,42⟩ 161 22 61283
    (Carrier.stop 162 schedule gridOrder006) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61283 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61283 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 121, 123, 124, 129, 133, 135, 136, 139, 140, 141, 142, 144, 145, 147, 151, 153, 155, 156, 157, 158, 159]

theorem transferred : RawEntry witness split 61283 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61283 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61283 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=61283) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61283+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=61283) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61283 frame ∧
      Highway (fun i => orbit v (61283+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order006
