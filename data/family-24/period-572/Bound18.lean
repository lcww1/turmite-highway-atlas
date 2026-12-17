import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound18 184 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000001002003004005006007000001002003004005006000000000000001002003000000001000001000001002003004005000000001000001000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 19 "" 16384 2844
#last_grid gridBound18 runBound18

namespace Bound18
def rule := Lift.literal 183 [6, 14, 22, 30, 38, 46, 47, 48, 50, 52, 53, 59, 61, 63, 64, 68, 69, 70, 71, 78, 86]
def split : Second.Split 6 := ⟨0,2,4,3,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000001002003004005006007000001002003004005006000000000000001002003000000001000001000001002003004005000000001000001000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 50, 52, 53, 59, 61, 63, 64, 68, 69, 70, 71, 78, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=183) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 50, 52, 53, 59, 61, 63, 64, 68, 69, 70, 71, 78, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 2844 (start 19) gridBound18 := runBound18

theorem grid : Lift.gate 184 13 19 frame split 22353
    (Carrier.stop 184 schedule gridBound18) = true := by decide +kernel

theorem entered : Lift.Entry rule 22353 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-13,43,30⟩ 92 19 22353
    (Carrier.stop 184 schedule gridBound18) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22353 ≤ 92 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 92 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 92 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22353 frame ∧
      Highway (fun i => orbit v (22353+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=92) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound18
