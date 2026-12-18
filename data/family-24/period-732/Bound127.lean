import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound127 184 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068000000001000001002003000000001002000000000001002000001002003000000001002000001002003004005000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 24 "" 16384 2539
#last_grid gridBound127 runBound127

namespace Bound127
def rule := Lift.literal 183 [8, 18, 28, 38, 48, 57, 63, 66, 67, 71, 74, 75, 76, 79, 80, 84, 86, 87]
def split : Second.Split 8 := ⟨3,6,7,2,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,24),.north⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068000000001000001002003000000001002000000000001002000001002003000000001002000001002003004005000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[8, 18, 28, 38, 48, 57, 63, 66, 67, 71, 74, 75, 76, 79, 80, 84, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=183) (rs:=[8, 18, 28, 38, 48, 57, 63, 66, 67, 71, 74, 75, 76, 79, 80, 84, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 2539 (start 24) gridBound127 := runBound127

theorem grid : Lift.gate 184 13 24 frame split 24637
    (Carrier.stop 184 schedule gridBound127) = true := by decide +kernel

theorem entered : Lift.Entry rule 24637 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-20,-9,32,35⟩ 92 24 24637
    (Carrier.stop 184 schedule gridBound127) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24637 ≤ 92 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 92 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 92 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24637 frame ∧
      Highway (fun i => orbit v (24637+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=92) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound127
