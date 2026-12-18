import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder265 107 0xa00000000000000100200300400500600700800900000000000000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 1440
#last_grid gridOrder265 runOrder265

namespace Order265
def rule := Lift.literal 106 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 102, 103, 104, 105]
def split : Second.Split 9 := ⟨3,2,5,3,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00000000000000100200300400500600700800900000000000000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 107 schedule :=
  Lift.checked (k:=106) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 102, 103, 104, 105]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=106) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 102, 103, 104, 105]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 107 schedule 1440 (start 12) gridOrder265 := runOrder265

theorem grid : Lift.gate 107 13 12 frame split 12541
    (Carrier.stop 107 schedule gridOrder265) = true := by decide +kernel

theorem entered : Lift.Entry rule 12541 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,21,24⟩ 106 12 12541
    (Carrier.stop 107 schedule gridOrder265) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12541 ≤ 106 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 12541 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 102, 103, 104, 105]

theorem transferred : RawEntry witness split 12541 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 12541 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 12541 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12541) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (12541+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12541) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 106 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12541 frame ∧
      Highway (fun i => orbit v (12541+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=106) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order265
