import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound40 182 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064000001002003004005006007000001002003004005006007000001002000000000001002000000000000000000000000001000001000001002003000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 5391
#last_grid gridBound40 runBound40

namespace Bound40
def rule := Lift.literal 181 [6, 14, 22, 30, 38, 45, 46, 47, 48, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 71, 79, 87]
def split : Second.Split 6 := ⟨2,4,1,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,7),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064000001002003004005006007000001002003004005006007000001002000000000001002000000000000000000000000001000001000001002003000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 71, 79, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=181) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 71, 79, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 5391 (start 23) gridBound40 := runBound40

theorem grid : Lift.gate 182 28 23 frame split 34747
    (Carrier.stop 182 schedule gridBound40) = true := by decide +kernel

theorem entered : Lift.Entry rule 34747 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-9,47,41⟩ 91 23 34747
    (Carrier.stop 182 schedule gridBound40) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34747 ≤ 91 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 91 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 91 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34747 frame ∧
      Highway (fun i => orbit v (34747+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=91) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound40
