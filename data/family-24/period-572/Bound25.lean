import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound25 154 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000000000000000000001000001000000000001002003004005000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 14 "" 16384 2580
#last_grid gridBound25 runBound25

namespace Bound25
def rule := Lift.literal 153 [6, 14, 22, 30, 38, 45, 46, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63]
def split : Second.Split 6 := ⟨0,3,4,3,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,19),.north⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000000000000000000001000001000000000001002003004005000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[6, 14, 22, 30, 38, 45, 46, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=153) (rs:=[6, 14, 22, 30, 38, 45, 46, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 2580 (start 14) gridBound25 := runBound25

theorem grid : Lift.gate 154 14 14 frame split 19131
    (Carrier.stop 154 schedule gridBound25) = true := by decide +kernel

theorem entered : Lift.Entry rule 19131 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-10,-12,34,34⟩ 77 14 19131
    (Carrier.stop 154 schedule gridBound25) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19131 ≤ 77 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 77 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 77 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19131 frame ∧
      Highway (fun i => orbit v (19131+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=77) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound25
