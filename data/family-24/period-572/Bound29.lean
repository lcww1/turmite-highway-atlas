import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound29 174 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d000001002003004005006007000001002003004005006000000000000000001002003004000000000000000000001002000000001002003000001000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 22 "" 16384 4072
#last_grid gridBound29 runBound29

namespace Bound29
def rule := Lift.literal 173 [6, 14, 22, 30, 38, 47, 49, 53, 54, 57, 58, 59, 60, 61, 62, 67, 68, 69, 70, 71, 78, 86]
def split : Second.Split 6 := ⟨0,4,1,3,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-8),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d000001002003004005006007000001002003004005006000000000000000001002003004000000000000000000001002000000001002003000001000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[6, 14, 22, 30, 38, 47, 49, 53, 54, 57, 58, 59, 60, 61, 62, 67, 68, 69, 70, 71, 78, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=173) (rs:=[6, 14, 22, 30, 38, 47, 49, 53, 54, 57, 58, 59, 60, 61, 62, 67, 68, 69, 70, 71, 78, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 4072 (start 22) gridBound29 := runBound29

theorem grid : Lift.gate 174 17 22 frame split 28249
    (Carrier.stop 174 schedule gridBound29) = true := by decide +kernel

theorem entered : Lift.Entry rule 28249 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-13,39,35⟩ 87 22 28249
    (Carrier.stop 174 schedule gridBound29) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28249 ≤ 87 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 87 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 87 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28249 frame ∧
      Highway (fun i => orbit v (28249+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=87) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound29
