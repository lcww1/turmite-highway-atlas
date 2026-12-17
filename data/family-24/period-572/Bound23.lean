import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound23 158 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055000001002003004005006000001002000000001002003000001000001000000001000001000001002003004005000001002003004005006007008009000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 28 "" 16384 2764
#last_grid gridBound23 runBound23

namespace Bound23
def rule := Lift.literal 157 [6, 14, 22, 30, 38, 48, 54, 56, 58, 59, 61, 63, 67, 68, 71, 78]
def split : Second.Split 6 := ⟨3,1,4,0,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,0),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055000001002003004005006000001002000000001002003000001000001000000001000001000001002003004005000001002003004005006007008009000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[6, 14, 22, 30, 38, 48, 54, 56, 58, 59, 61, 63, 67, 68, 71, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=157) (rs:=[6, 14, 22, 30, 38, 48, 54, 56, 58, 59, 61, 63, 67, 68, 71, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 2764 (start 28) gridBound23 := runBound23

theorem grid : Lift.gate 158 23 28 frame split 23445
    (Carrier.stop 158 schedule gridBound23) = true := by decide +kernel

theorem entered : Lift.Entry rule 23445 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-24,-11,38,39⟩ 79 28 23445
    (Carrier.stop 158 schedule gridBound23) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23445 ≤ 79 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 79 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 79 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23445 frame ∧
      Highway (fun i => orbit v (23445+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=79) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound23
