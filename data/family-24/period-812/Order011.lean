import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder011 108 0xa00000100200000000100000100200300000000000100000100200000100200300000000100200300000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1683
#last_grid gridOrder011 runOrder011

namespace Order011
def rule := Lift.literal 107 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 89, 92, 94, 95, 96, 100, 102, 103, 106]
def split : Second.Split 9 := ⟨6,6,8,0,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00000100200000000100000100200300000000000100000100200000100200300000000100200300000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 108 schedule :=
  Lift.checked (k:=107) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 89, 92, 94, 95, 96, 100, 102, 103, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=107) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 89, 92, 94, 95, 96, 100, 102, 103, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 108 schedule 1683 (start 11) gridOrder011 := runOrder011

theorem grid : Lift.gate 108 14 11 frame split 16163
    (Carrier.stop 108 schedule gridOrder011) = true := by decide +kernel

theorem entered : Lift.Entry rule 16163 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,25,27⟩ 107 11 16163
    (Carrier.stop 108 schedule gridOrder011) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16163 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16163 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 106 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 89, 92, 94, 95, 96, 100, 102, 103, 106]

theorem transferred : RawEntry witness split 16163 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16163 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16163 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16163) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16163+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16163) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16163 frame ∧
      Highway (fun i => orbit v (16163+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order011
