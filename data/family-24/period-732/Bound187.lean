import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound187 194 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007008000001002000001000000001000000000001002000001002003000001002003000001000001002003004000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1335
#last_grid gridBound187 runBound187

namespace Bound187
def rule := Lift.literal 193 [8, 18, 28, 38, 48, 57, 58, 59, 64, 66, 70, 74, 77, 78, 79, 81, 82, 84, 87, 96]
def split : Second.Split 8 := ⟨2,6,7,3,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067068069000001002003004005006007008000001002000001000000001000000000001002000001002003000001002003000001000001002003004000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 64, 66, 70, 74, 77, 78, 79, 81, 82, 84, 87, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=193) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 64, 66, 70, 74, 77, 78, 79, 81, 82, 84, 87, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 1335 (start 11) gridBound187 := runBound187

theorem grid : Lift.gate 194 21 11 frame split 14136
    (Carrier.stop 194 schedule gridBound187) = true := by decide +kernel

theorem entered : Lift.Entry rule 14136 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-15,27,29⟩ 97 11 14136
    (Carrier.stop 194 schedule gridBound187) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14136 ≤ 97 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 97 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 97 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14136 frame ∧
      Highway (fun i => orbit v (14136+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=97) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound187
