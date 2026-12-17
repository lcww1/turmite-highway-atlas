import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound113 184 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065000001002003004005006007000001000000000000001002003004000001000001002000001000000000000000000000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1155
#last_grid gridBound113 runBound113

namespace Bound113
def rule := Lift.literal 183 [7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 61, 62, 63, 64, 66, 69, 71, 76, 77, 78, 79, 81, 89]
def split : Second.Split 7 := ⟨2,3,6,2,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065000001002003004005006007000001000000000000001002003004000001000001002000001000000000000000000000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 61, 62, 63, 64, 66, 69, 71, 76, 77, 78, 79, 81, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=183) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 59, 60, 61, 62, 63, 64, 66, 69, 71, 76, 77, 78, 79, 81, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 1155 (start 11) gridBound113 := runBound113

theorem grid : Lift.gate 184 19 11 frame split 10576
    (Carrier.stop 184 schedule gridBound113) = true := by decide +kernel

theorem entered : Lift.Entry rule 10576 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-13,27,23⟩ 92 11 10576
    (Carrier.stop 184 schedule gridBound113) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 10576 ≤ 92 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 92 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 92 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 10576 frame ∧
      Highway (fun i => orbit v (10576+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=92) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound113
