import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder207 177 0xa00b00c00d00e00f00000100200300400000100000100000100200300400000000100000100200300400500600700000000100200300000100000000000000100200000100000100200000100200000000100000100200000000100200300400000000000100200300400500600000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 11019
#last_grid gridOrder207 runOrder207

namespace Order207
def rule := Lift.literal 176 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 161, 163, 165, 170]
def split : Second.Split 9 := ⟨4,3,2,2,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xa00b00c00d00e00f00000100200300400000100000100000100200300400000000100000100200300400500600700000000100200300000100000000000000100200000100000100200000100200000000100000100200000000100200300400000000000100200300400500600000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 161, 163, 165, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=176) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 161, 163, 165, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 11019 (start 23) gridOrder207 := runOrder207

theorem grid : Lift.gate 177 14 23 frame split 71547
    (Carrier.stop 177 schedule gridOrder207) = true := by decide +kernel

theorem entered : Lift.Entry rule 71547 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-17,41,48⟩ 176 23 71547
    (Carrier.stop 177 schedule gridOrder207) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71547 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71547 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 110, 111, 112, 117, 118, 121, 123, 124, 127, 130, 132, 135, 136, 137, 138, 140, 144, 145, 153, 155, 156, 161, 163, 165, 170]

theorem transferred : RawEntry witness split 71547 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71547 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71547 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=71547) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71547+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=71547) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71547 frame ∧
      Highway (fun i => orbit v (71547+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order207
