import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder231 136 0xa00b00c00000100200300400500600700000100200000000000100000100200000000000000000000000100200300400000100200300400500600700800900000100000000000100200000000100000000100200000000000100000100200300400000000000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 3253
#last_grid gridOrder231 runOrder231

namespace Order231
def rule := Lift.literal 135 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 75, 77, 78, 79, 82, 83, 85, 86, 89, 90, 91, 93, 103, 108, 109, 110, 111, 112, 113, 114, 117, 119, 120, 121, 124, 132]
def split : Second.Split 9 := ⟨4,0,8,2,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00000100200300400500600700000100200000000000100000100200000000000000000000000100200300400000100200300400500600700800900000100000000000100200000000100000000100200000000000100000100200300400000000000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 75, 77, 78, 79, 82, 83, 85, 86, 89, 90, 91, 93, 103, 108, 109, 110, 111, 112, 113, 114, 117, 119, 120, 121, 124, 132]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=135) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 75, 77, 78, 79, 82, 83, 85, 86, 89, 90, 91, 93, 103, 108, 109, 110, 111, 112, 113, 114, 117, 119, 120, 121, 124, 132]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 3253 (start 12) gridOrder231 := runOrder231

theorem grid : Lift.gate 136 13 12 frame split 24059
    (Carrier.stop 136 schedule gridOrder231) = true := by decide +kernel

theorem entered : Lift.Entry rule 24059 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,25,34⟩ 135 12 24059
    (Carrier.stop 136 schedule gridOrder231) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24059 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24059 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 132 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 75, 77, 78, 79, 82, 83, 85, 86, 89, 90, 91, 93, 103, 108, 109, 110, 111, 112, 113, 114, 117, 119, 120, 121, 124, 132]

theorem transferred : RawEntry witness split 24059 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24059 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24059 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24059) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24059+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24059) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24059 frame ∧
      Highway (fun i => orbit v (24059+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order231
