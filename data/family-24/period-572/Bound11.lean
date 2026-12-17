import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound11 158 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055000001002003004005006007008009000001002000001002000001000001000001002000001002000001002003000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 29 "" 16384 4124
#last_grid gridBound11 runBound11

namespace Bound11
def rule := Lift.literal 157 [6, 14, 22, 30, 38, 45, 46, 47, 48, 52, 55, 58, 60, 62, 65, 68, 78]
def split : Second.Split 6 := ⟨0,1,4,3,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-28),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055000001002003004005006007008009000001002000001002000001000001000001002000001002000001002003000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 52, 55, 58, 60, 62, 65, 68, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=157) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 52, 55, 58, 60, 62, 65, 68, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 4124 (start 29) gridBound11 := runBound11

theorem grid : Lift.gate 158 13 29 frame split 28581
    (Carrier.stop 158 schedule gridBound11) = true := by decide +kernel

theorem entered : Lift.Entry rule 28581 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-25,-29,41,38⟩ 79 29 28581
    (Carrier.stop 158 schedule gridBound11) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28581 ≤ 79 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 79 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 79 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28581 frame ∧
      Highway (fun i => orbit v (28581+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=79) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound11
