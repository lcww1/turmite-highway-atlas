import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound97 174 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064000000000000000000000001000001000001002000001002003000001002003000001000001002003000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1287
#last_grid gridBound97 runBound97

namespace Bound97
def rule := Lift.literal 173 [7, 16, 25, 34, 43, 51, 52, 53, 57, 59, 63, 67, 70, 72, 74, 75, 76, 77, 78, 79, 80]
def split : Second.Split 7 := ⟨2,5,6,2,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064000000000000000000000001000001000001002000001002003000001002003000001000001002003000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 57, 59, 63, 67, 70, 72, 74, 75, 76, 77, 78, 79, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=173) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 57, 59, 63, 67, 70, 72, 74, 75, 76, 77, 78, 79, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 1287 (start 11) gridBound97 := runBound97

theorem grid : Lift.gate 174 21 11 frame split 12128
    (Carrier.stop 174 schedule gridBound97) = true := by decide +kernel

theorem entered : Lift.Entry rule 12128 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-15,27,29⟩ 87 11 12128
    (Carrier.stop 174 schedule gridBound97) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12128 ≤ 87 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 87 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 87 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12128 frame ∧
      Highway (fun i => orbit v (12128+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=87) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound97
