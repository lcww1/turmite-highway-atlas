import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound06 176 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f000001002003004005006007000001002003004005006007000001002000001000001002003004000001000001000000001002000001000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 28 "" 16384 5813
#last_grid gridBound06 runBound06

namespace Bound06
def rule := Lift.literal 175 [6, 14, 22, 30, 38, 45, 46, 49, 50, 52, 55, 56, 58, 60, 65, 67, 70, 78, 86]
def split : Second.Split 6 := ⟨0,0,6,3,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,-3),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f000001002003004005006007000001002003004005006007000001002000001000001002003004000001000001000000001002000001000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 52, 55, 56, 58, 60, 65, 67, 70, 78, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=175) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 52, 55, 56, 58, 60, 65, 67, 70, 78, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 5813 (start 28) gridBound06 := runBound06

theorem grid : Lift.gate 176 21 28 frame split 36631
    (Carrier.stop 176 schedule gridBound06) = true := by decide +kernel

theorem entered : Lift.Entry rule 36631 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-24,-12,45,39⟩ 88 28 36631
    (Carrier.stop 176 schedule gridBound06) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36631 ≤ 88 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 88 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 88 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36631 frame ∧
      Highway (fun i => orbit v (36631+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=88) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound06
