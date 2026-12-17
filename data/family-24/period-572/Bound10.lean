import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound10 190 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065000001002003004005006007000001002003004005006007000001002003004005006000000000001000000001002000000001000000000000001002003000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 17 "" 16384 2623
#last_grid gridBound10 runBound10

namespace Bound10
def rule := Lift.literal 189 [6, 14, 22, 30, 38, 46, 53, 57, 58, 59, 60, 62, 63, 66, 67, 69, 70, 71, 78, 86, 94]
def split : Second.Split 6 := ⟨3,3,3,0,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,6),.north⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065000001002003004005006007000001002003004005006007000001002003004005006000000000001000000001002000000001000000000000001002003000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[6, 14, 22, 30, 38, 46, 53, 57, 58, 59, 60, 62, 63, 66, 67, 69, 70, 71, 78, 86, 94]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=189) (rs:=[6, 14, 22, 30, 38, 46, 53, 57, 58, 59, 60, 62, 63, 66, 67, 69, 70, 71, 78, 86, 94]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 2623 (start 17) gridBound10 := runBound10

theorem grid : Lift.gate 190 19 17 frame split 20721
    (Carrier.stop 190 schedule gridBound10) = true := by decide +kernel

theorem entered : Lift.Entry rule 20721 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-18,34,32⟩ 95 17 20721
    (Carrier.stop 190 schedule gridBound10) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20721 ≤ 95 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 95 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 95 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20721 frame ∧
      Highway (fun i => orbit v (20721+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=95) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound10
