import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound33 188 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007000000000000000000001002000001002003004000001000000000001002003000000000001002000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 21 "" 16384 4553
#last_grid gridBound33 runBound33

namespace Bound33
def rule := Lift.literal 187 [7, 16, 25, 34, 43, 51, 52, 55, 58, 59, 60, 64, 65, 66, 68, 73, 76, 77, 78, 79, 80, 81, 89]
def split : Second.Split 7 := ⟨4,1,6,0,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-7),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007000000000000000000001002000001002003004000001000000000001002003000000000001002000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 58, 59, 60, 64, 65, 66, 68, 73, 76, 77, 78, 79, 80, 81, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=187) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 58, 59, 60, 64, 65, 66, 68, 73, 76, 77, 78, 79, 80, 81, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 4553 (start 21) gridBound33 := runBound33

theorem grid : Lift.gate 188 29 21 frame split 34927
    (Carrier.stop 188 schedule gridBound33) = true := by decide +kernel

theorem entered : Lift.Entry rule 34927 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-24,37,47⟩ 94 21 34927
    (Carrier.stop 188 schedule gridBound33) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34927 ≤ 94 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 94 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 94 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34927 frame ∧
      Highway (fun i => orbit v (34927+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=94) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound33
