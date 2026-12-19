import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder063 147 0xb00c00d00000000000000100200000100000100000100200000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 1917
#last_grid gridOrder063 runOrder063

namespace Order063
def rule := Lift.literal 146 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 130, 133, 135, 137, 140, 141, 142, 143]
def split : Second.Split 10 := ⟨7,3,2,0,5,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00c00d00000000000000100200000100000100000100200000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 130, 133, 135, 137, 140, 141, 142, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=146) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 130, 133, 135, 137, 140, 141, 142, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 1917 (start 14) gridOrder063 := runOrder063

theorem grid : Lift.gate 147 13 14 frame split 18655
    (Carrier.stop 147 schedule gridOrder063) = true := by decide +kernel

theorem entered : Lift.Entry rule 18655 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,25,25⟩ 146 14 18655
    (Carrier.stop 147 schedule gridOrder063) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18655 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18655 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 130, 133, 135, 137, 140, 141, 142, 143]

theorem transferred : RawEntry witness split 18655 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18655 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18655 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18655) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18655+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18655) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18655 frame ∧
      Highway (fun i => orbit v (18655+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order063
