import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound69 170 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f000000000000001000001000001002000000000001000001002003000000001000000001002000000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 25 "" 16384 4465
#last_grid gridBound69 runBound69

namespace Bound69
def rule := Lift.literal 169 [7, 16, 25, 34, 43, 51, 52, 55, 56, 59, 60, 62, 63, 67, 69, 70, 71, 74, 76, 78, 79, 80, 81]
def split : Second.Split 7 := ⟨3,3,2,1,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f000000000000001000001000001002000000000001000001002003000000001000000001002000000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 56, 59, 60, 62, 63, 67, 69, 70, 71, 74, 76, 78, 79, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=169) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 56, 59, 60, 62, 63, 67, 69, 70, 71, 74, 76, 78, 79, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 4465 (start 25) gridBound69 := runBound69

theorem grid : Lift.gate 170 14 25 frame split 33843
    (Carrier.stop 170 schedule gridBound69) = true := by decide +kernel

theorem entered : Lift.Entry rule 33843 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-21,-13,40,41⟩ 85 25 33843
    (Carrier.stop 170 schedule gridBound69) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33843 ≤ 85 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 85 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 85 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33843 frame ∧
      Highway (fun i => orbit v (33843+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=85) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound69
