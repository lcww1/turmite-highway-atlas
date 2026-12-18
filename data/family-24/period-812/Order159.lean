import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder159 120 0xa00b00c00d00000000000100200300400500000000100200300400500000100200000000000100200300400500600000000000000100000100000000000100000100000100200300000000100200000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2928
#last_grid gridOrder159 runOrder159

namespace Order159
def rule := Lift.literal 119 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 95, 96, 97, 100, 106, 107, 113, 114, 115]
def split : Second.Split 9 := ⟨1,7,9,5,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xa00b00c00d00000000000100200300400500000000100200300400500000100200000000000100200300400500600000000000000100000100000000000100000100000100200300000000100200000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 120 schedule :=
  Lift.checked (k:=119) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 95, 96, 97, 100, 106, 107, 113, 114, 115]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=119) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 95, 96, 97, 100, 106, 107, 113, 114, 115]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 120 schedule 2928 (start 13) gridOrder159 := runOrder159

theorem grid : Lift.gate 120 13 13 frame split 22493
    (Carrier.stop 120 schedule gridOrder159) = true := by decide +kernel

theorem entered : Lift.Entry rule 22493 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-19,27,33⟩ 119 13 22493
    (Carrier.stop 120 schedule gridOrder159) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22493 ≤ 119 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22493 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 115 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 86, 87, 88, 95, 96, 97, 100, 106, 107, 113, 114, 115]

theorem transferred : RawEntry witness split 22493 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22493 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22493 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22493) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22493+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22493) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 119 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22493 frame ∧
      Highway (fun i => orbit v (22493+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=119) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order159
