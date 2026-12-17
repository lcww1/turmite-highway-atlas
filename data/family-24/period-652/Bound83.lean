import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound83 176 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000000000001000000000000001000001002000001002003000000000001002003004005006000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 17 "" 16384 2456
#last_grid gridBound83 runBound83

namespace Bound83
def rule := Lift.literal 175 [7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 62, 63, 67, 70, 72, 73, 74, 75, 77, 78, 79]
def split : Second.Split 7 := ⟨1,4,3,3,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000000000001000000000000001000001002000001002003000000000001002003004005006000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 62, 63, 67, 70, 72, 73, 74, 75, 77, 78, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=175) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 62, 63, 67, 70, 72, 73, 74, 75, 77, 78, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 2456 (start 17) gridBound83 := runBound83

theorem grid : Lift.gate 176 13 17 frame split 18873
    (Carrier.stop 176 schedule gridBound83) = true := by decide +kernel

theorem entered : Lift.Entry rule 18873 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-15,27,35⟩ 88 17 18873
    (Carrier.stop 176 schedule gridBound83) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18873 ≤ 88 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 88 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 88 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18873 frame ∧
      Highway (fun i => orbit v (18873+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=88) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound83
