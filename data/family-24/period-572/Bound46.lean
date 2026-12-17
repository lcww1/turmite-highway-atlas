import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound46 186 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007000001002003004005006000001000001000001002000001002003004000000000001002003004005000001000000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 3566
#last_grid gridBound46 runBound46

namespace Bound46
def rule := Lift.literal 185 [6, 14, 22, 30, 38, 45, 46, 48, 49, 51, 57, 58, 59, 64, 67, 69, 71, 78, 86]
def split : Second.Split 6 := ⟨2,3,2,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-4),.west⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007000001002003004005006000001000001000001002000001002003004000000000001002003004005000001000000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 49, 51, 57, 58, 59, 64, 67, 69, 71, 78, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=185) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 49, 51, 57, 58, 59, 64, 67, 69, 71, 78, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 3566 (start 23) gridBound46 := runBound46

theorem grid : Lift.gate 186 31 23 frame split 24108
    (Carrier.stop 186 schedule gridBound46) = true := by decide +kernel

theorem entered : Lift.Entry rule 24108 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-19,33,35⟩ 93 23 24108
    (Carrier.stop 186 schedule gridBound46) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24108 ≤ 93 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 93 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 93 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24108 frame ∧
      Highway (fun i => orbit v (24108+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=93) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound46
