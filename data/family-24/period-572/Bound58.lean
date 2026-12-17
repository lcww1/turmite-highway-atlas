import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound58 186 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007000001002003004005006007000000000000000000001000001002003000001002003004000001000001002000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 19 "" 16384 3921
#last_grid gridBound58 runBound58

namespace Bound58
def rule := Lift.literal 185 [6, 14, 22, 30, 38, 45, 47, 49, 52, 54, 59, 63, 65, 66, 67, 68, 69, 70, 78, 86]
def split : Second.Split 6 := ⟨1,3,2,2,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007000001002003004005006007000000000000000000001000001002003000001002003004000001000001002000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 52, 54, 59, 63, 65, 66, 67, 68, 69, 70, 78, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=185) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 52, 54, 59, 63, 65, 66, 67, 68, 69, 70, 78, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 3921 (start 19) gridBound58 := runBound58

theorem grid : Lift.gate 186 13 19 frame split 27183
    (Carrier.stop 186 schedule gridBound58) = true := by decide +kernel

theorem entered : Lift.Entry rule 27183 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-12,39,38⟩ 93 19 27183
    (Carrier.stop 186 schedule gridBound58) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27183 ≤ 93 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 93 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 93 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27183 frame ∧
      Highway (fun i => orbit v (27183+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=93) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound58
