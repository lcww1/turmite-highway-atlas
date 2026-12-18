import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder109 107 0xa00b00000000100200300400000000100200300400500600000100000100200000100000100200300000000100200000100000100200000000000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 1768
#last_grid gridOrder109 runOrder109

namespace Order109
def rule := Lift.literal 106 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 73, 75, 78, 79, 83, 85, 88, 90, 97, 98, 103, 104]
def split : Second.Split 9 := ⟨5,5,0,1,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xa00b00000000100200300400000000100200300400500600000100000100200000100000100200300000000100200000100000100200000000000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 107 schedule :=
  Lift.checked (k:=106) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 73, 75, 78, 79, 83, 85, 88, 90, 97, 98, 103, 104]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=106) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 73, 75, 78, 79, 83, 85, 88, 90, 97, 98, 103, 104]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 107 schedule 1768 (start 12) gridOrder109 := runOrder109

theorem grid : Lift.gate 107 18 12 frame split 16782
    (Carrier.stop 107 schedule gridOrder109) = true := by decide +kernel

theorem entered : Lift.Entry rule 16782 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,29,27⟩ 106 12 16782
    (Carrier.stop 107 schedule gridOrder109) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16782 ≤ 106 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16782 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 104 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 73, 75, 78, 79, 83, 85, 88, 90, 97, 98, 103, 104]

theorem transferred : RawEntry witness split 16782 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16782 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16782 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16782) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16782+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16782) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 106 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16782 frame ∧
      Highway (fun i => orbit v (16782+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=106) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order109
