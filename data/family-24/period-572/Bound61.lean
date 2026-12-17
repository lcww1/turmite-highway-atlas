import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound61 166 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d000001002003004005006000001000000000000001000001002000000001000000000000001000001002000001002003004000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 25 "" 16384 3065
#last_grid gridBound61 runBound61

namespace Bound61
def rule := Lift.literal 165 [6, 14, 22, 30, 38, 45, 50, 53, 55, 56, 57, 58, 60, 61, 64, 66, 67, 68, 69, 71, 78]
def split : Second.Split 6 := ⟨2,1,1,1,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,3),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d000001002003004005006000001000000000000001000001002000000001000000000000001000001002000001002003004000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[6, 14, 22, 30, 38, 45, 50, 53, 55, 56, 57, 58, 60, 61, 64, 66, 67, 68, 69, 71, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=165) (rs:=[6, 14, 22, 30, 38, 45, 50, 53, 55, 56, 57, 58, 60, 61, 64, 66, 67, 68, 69, 71, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 3065 (start 25) gridBound61 := runBound61

theorem grid : Lift.gate 166 23 25 frame split 23055
    (Carrier.stop 166 schedule gridBound61) = true := by decide +kernel

theorem entered : Lift.Entry rule 23055 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-21,-8,37,34⟩ 83 25 23055
    (Carrier.stop 166 schedule gridBound61) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23055 ≤ 83 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 83 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 83 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23055 frame ∧
      Highway (fun i => orbit v (23055+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=83) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound61
