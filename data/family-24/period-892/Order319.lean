import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder319 119 0xb00000100000000000000100000100200300400500000000000100200000100200000000100000100200000000100000000100200300000000100200300400000000100200300000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 2451
#last_grid gridOrder319 runOrder319

namespace Order319
def rule := Lift.literal 118 [10, 22, 34, 46, 58, 69, 71, 75, 76, 81, 82, 86, 87, 89, 90, 93, 95, 96, 99, 102, 103, 104, 110, 112, 113, 114, 115, 117]
def split : Second.Split 10 := ⟨3,2,0,4,6,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00000100000000000000100000100200300400500000000000100200000100200000000100000100200000000100000000100200300000000100200300400000000100200300000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 119 schedule :=
  Lift.checked (k:=118) (rs:=[10, 22, 34, 46, 58, 69, 71, 75, 76, 81, 82, 86, 87, 89, 90, 93, 95, 96, 99, 102, 103, 104, 110, 112, 113, 114, 115, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=118) (rs:=[10, 22, 34, 46, 58, 69, 71, 75, 76, 81, 82, 86, 87, 89, 90, 93, 95, 96, 99, 102, 103, 104, 110, 112, 113, 114, 115, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 119 schedule 2451 (start 18) gridOrder319 := runOrder319

theorem grid : Lift.gate 119 13 18 frame split 26499
    (Carrier.stop 119 schedule gridOrder319) = true := by decide +kernel

theorem entered : Lift.Entry rule 26499 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-12,30,32⟩ 118 18 26499
    (Carrier.stop 119 schedule gridOrder319) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26499 ≤ 118 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26499 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 117 [10, 22, 34, 46, 58, 69, 71, 75, 76, 81, 82, 86, 87, 89, 90, 93, 95, 96, 99, 102, 103, 104, 110, 112, 113, 114, 115, 117]

theorem transferred : RawEntry witness split 26499 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26499 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26499 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26499) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26499+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26499) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 118 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26499 frame ∧
      Highway (fun i => orbit v (26499+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=118) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order319
