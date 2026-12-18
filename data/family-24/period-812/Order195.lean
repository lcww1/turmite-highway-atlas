import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder195 119 0xa00b00c00000100000000100000100200000000100200000100200000100200000000100000000100000000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 2780
#last_grid gridOrder195 runOrder195

namespace Order195
def rule := Lift.literal 118 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 94, 96, 97, 100, 103, 106, 107, 110, 112, 113, 115]
def split : Second.Split 9 := ⟨2,3,5,4,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00c00000100000000100000100200000000100200000100200000100200000000100000000100000000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 119 schedule :=
  Lift.checked (k:=118) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 94, 96, 97, 100, 103, 106, 107, 110, 112, 113, 115]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=118) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 94, 96, 97, 100, 103, 106, 107, 110, 112, 113, 115]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 119 schedule 2780 (start 19) gridOrder195 := runOrder195

theorem grid : Lift.gate 119 13 19 frame split 25545
    (Carrier.stop 119 schedule gridOrder195) = true := by decide +kernel

theorem entered : Lift.Entry rule 25545 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-15,37,32⟩ 118 19 25545
    (Carrier.stop 119 schedule gridOrder195) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25545 ≤ 118 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25545 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 115 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 94, 96, 97, 100, 103, 106, 107, 110, 112, 113, 115]

theorem transferred : RawEntry witness split 25545 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25545 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25545 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25545) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25545+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25545) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 118 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25545 frame ∧
      Highway (fun i => orbit v (25545+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=118) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order195
