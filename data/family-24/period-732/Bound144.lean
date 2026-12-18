import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound144 172 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000001002000001002003000001002003000000001000000001002000000000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1597
#last_grid gridBound144 runBound144

namespace Bound144
def rule := Lift.literal 171 [8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 68, 69, 71, 72, 76, 80, 83]
def split : Second.Split 8 := ⟨3,4,8,2,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060000001002000001002003000001002003000000001000000001002000000000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 68, 69, 71, 72, 76, 80, 83]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=171) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 68, 69, 71, 72, 76, 80, 83]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 1597 (start 11) gridBound144 := runBound144

theorem grid : Lift.gate 172 14 11 frame split 14483
    (Carrier.stop 172 schedule gridBound144) = true := by decide +kernel

theorem entered : Lift.Entry rule 14483 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-19,26,27⟩ 86 11 14483
    (Carrier.stop 172 schedule gridBound144) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14483 ≤ 86 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 86 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 86 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14483 frame ∧
      Highway (fun i => orbit v (14483+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=86) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound144
