import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder259 108 0xa00b00c00d00e00000000000100200300400500600000100000100200300000100200000000100000000100200300000100000100000000000100000100000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2255
#last_grid gridOrder259 runOrder259

namespace Order259
def rule := Lift.literal 107 [9, 20, 31, 42, 53, 63, 64, 66, 68, 70, 71, 72, 74, 76, 80, 81, 83, 84, 87, 91, 93, 100, 101, 102]
def split : Second.Split 9 := ⟨3,1,9,3,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00d00e00000000000100200300400500600000100000100200300000100200000000100000000100200300000100000100000000000100000100000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 108 schedule :=
  Lift.checked (k:=107) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 68, 70, 71, 72, 74, 76, 80, 81, 83, 84, 87, 91, 93, 100, 101, 102]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=107) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 68, 70, 71, 72, 74, 76, 80, 81, 83, 84, 87, 91, 93, 100, 101, 102]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 108 schedule 2255 (start 13) gridOrder259 := runOrder259

theorem grid : Lift.gate 108 14 13 frame split 18647
    (Carrier.stop 108 schedule gridOrder259) = true := by decide +kernel

theorem entered : Lift.Entry rule 18647 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-19,26,27⟩ 107 13 18647
    (Carrier.stop 108 schedule gridOrder259) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18647 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18647 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 102 [9, 20, 31, 42, 53, 63, 64, 66, 68, 70, 71, 72, 74, 76, 80, 81, 83, 84, 87, 91, 93, 100, 101, 102]

theorem transferred : RawEntry witness split 18647 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18647 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18647 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18647) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18647+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18647) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18647 frame ∧
      Highway (fun i => orbit v (18647+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order259
