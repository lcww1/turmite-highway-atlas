import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder264 103 0xa00000000000000000100000100200000000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 1362
#last_grid gridOrder264 runOrder264

namespace Order264
def rule := Lift.literal 102 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 95, 97, 98, 99, 100, 101]
def split : Second.Split 9 := ⟨3,5,5,3,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00000000000000000100000100200000000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 103 schedule :=
  Lift.checked (k:=102) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 95, 97, 98, 99, 100, 101]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=102) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 95, 97, 98, 99, 100, 101]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 103 schedule 1362 (start 12) gridOrder264 := runOrder264

theorem grid : Lift.gate 103 13 12 frame split 12329
    (Carrier.stop 103 schedule gridOrder264) = true := by decide +kernel

theorem entered : Lift.Entry rule 12329 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,21,24⟩ 102 12 12329
    (Carrier.stop 103 schedule gridOrder264) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12329 ≤ 102 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 12329 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 101 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 95, 97, 98, 99, 100, 101]

theorem transferred : RawEntry witness split 12329 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 12329 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 12329 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12329) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (12329+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12329) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 102 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12329 frame ∧
      Highway (fun i => orbit v (12329+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=102) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order264
