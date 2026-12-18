import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound38 180 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065000001000000001000001002003000001002003004005000001000000000001002003000001002003000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 14 "" 16384 1485
#last_grid gridBound38 runBound38

namespace Bound38
def rule := Lift.literal 179 [8, 18, 28, 38, 48, 57, 59, 63, 67, 68, 69, 71, 77, 81, 83, 84, 86]
def split : Second.Split 8 := ⟨0,4,2,5,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065000001000000001000001002003000001002003004005000001000000000001002003000001002003000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[8, 18, 28, 38, 48, 57, 59, 63, 67, 68, 69, 71, 77, 81, 83, 84, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=179) (rs:=[8, 18, 28, 38, 48, 57, 59, 63, 67, 68, 69, 71, 77, 81, 83, 84, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 1485 (start 14) gridBound38 := runBound38

theorem grid : Lift.gate 180 13 14 frame split 15023
    (Carrier.stop 180 schedule gridBound38) = true := by decide +kernel

theorem entered : Lift.Entry rule 15023 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-10,-12,24,25⟩ 90 14 15023
    (Carrier.stop 180 schedule gridBound38) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15023 ≤ 90 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 90 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 90 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15023 frame ∧
      Highway (fun i => orbit v (15023+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=90) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound38
