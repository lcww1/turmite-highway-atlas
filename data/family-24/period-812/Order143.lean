import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder143 162 0xa00b00c00000100200000000100200000000000100200300000000100200300000100000100000100200000100200000000000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 5635
#last_grid gridOrder143 runOrder143

namespace Order143
def rule := Lift.literal 161 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 140, 144, 145, 149, 150, 151, 154, 155, 158]
def split : Second.Split 9 := ⟨1,6,3,5,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xa00b00c00000100200000000100200000000000100200300000000100200300000100000100000100200000100200000000000100000000000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 140, 144, 145, 149, 150, 151, 154, 155, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=161) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 140, 144, 145, 149, 150, 151, 154, 155, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 5635 (start 21) gridOrder143 := runOrder143

theorem grid : Lift.gate 162 27 21 frame split 44813
    (Carrier.stop 162 schedule gridOrder143) = true := by decide +kernel

theorem entered : Lift.Entry rule 44813 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,40,35⟩ 161 21 44813
    (Carrier.stop 162 schedule gridOrder143) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44813 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44813 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 158 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 123, 124, 125, 126, 128, 129, 130, 133, 136, 138, 140, 144, 145, 149, 150, 151, 154, 155, 158]

theorem transferred : RawEntry witness split 44813 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44813 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44813 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=44813) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44813+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=44813) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44813 frame ∧
      Highway (fun i => orbit v (44813+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order143
