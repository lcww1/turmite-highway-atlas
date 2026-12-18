import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound135 160 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058000001000000001000000000001000000000000001002003004005006000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1057
#last_grid gridBound135 runBound135

namespace Bound135
def rule := Lift.literal 159 [8, 18, 28, 38, 48, 57, 58, 60, 67, 68, 69, 70, 72, 73, 74, 76, 77, 79]
def split : Second.Split 8 := ⟨3,5,8,2,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058000001000000001000000000001000000000000001002003004005006000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 67, 68, 69, 70, 72, 73, 74, 76, 77, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=159) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 67, 68, 69, 70, 72, 73, 74, 76, 77, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 1057 (start 11) gridBound135 := runBound135

theorem grid : Lift.gate 160 13 11 frame split 10807
    (Carrier.stop 160 schedule gridBound135) = true := by decide +kernel

theorem entered : Lift.Entry rule 10807 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-18,25,24⟩ 80 11 10807
    (Carrier.stop 160 schedule gridBound135) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 10807 ≤ 80 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 80 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 80 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 10807 frame ∧
      Highway (fun i => orbit v (10807+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=80) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound135
