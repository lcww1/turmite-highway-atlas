import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound27 180 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063000001002003004005006007000001002003004005006007000000000001000000001002000001002000000000001002000000000000001000000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 22 "" 16384 4646
#last_grid gridBound27 runBound27

namespace Bound27
def rule := Lift.literal 179 [6, 14, 22, 30, 38, 45, 46, 47, 48, 49, 51, 52, 53, 54, 57, 58, 59, 62, 65, 66, 68, 69, 70, 78, 86]
def split : Second.Split 6 := ⟨3,1,0,0,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-18),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063000001002003004005006007000001002003004005006007000000000001000000001002000001002000000000001002000000000000001000000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 49, 51, 52, 53, 54, 57, 58, 59, 62, 65, 66, 68, 69, 70, 78, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=179) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 49, 51, 52, 53, 54, 57, 58, 59, 62, 65, 66, 68, 69, 70, 78, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 4646 (start 22) gridBound27 := runBound27

theorem grid : Lift.gate 180 13 22 frame split 26393
    (Carrier.stop 180 schedule gridBound27) = true := by decide +kernel

theorem entered : Lift.Entry rule 26393 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-19,33,37⟩ 90 22 26393
    (Carrier.stop 180 schedule gridBound27) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26393 ≤ 90 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 90 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 90 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26393 frame ∧
      Highway (fun i => orbit v (26393+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=90) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound27
