import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound53 182 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065000001002003004005006007000001002003004005006007008000001000000000000001002003004000001000000001002000000000000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 39 "" 16384 7609
#last_grid gridBound53 runBound53

namespace Bound53
def rule := Lift.literal 181 [6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 56, 57, 59, 64, 65, 66, 67, 69, 78, 86]
def split : Second.Split 6 := ⟨2,2,2,1,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-29),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065000001002003004005006007000001002003004005006007008000001000000000000001002003004000001000000001002000000000000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 56, 57, 59, 64, 65, 66, 67, 69, 78, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=181) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 56, 57, 59, 64, 65, 66, 67, 69, 78, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 7609 (start 39) gridBound53 := runBound53

theorem grid : Lift.gate 182 13 39 frame split 47803
    (Carrier.stop 182 schedule gridBound53) = true := by decide +kernel

theorem entered : Lift.Entry rule 47803 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-35,-30,53,45⟩ 91 39 47803
    (Carrier.stop 182 schedule gridBound53) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47803 ≤ 91 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 91 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 91 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47803 frame ∧
      Highway (fun i => orbit v (47803+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=91) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound53
