import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound21 180 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065000001002003004005006000001002003004005006000001002003004005006007008000000000000000000000001002003004000000001000001002000001000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 18 "" 16384 5864
#last_grid gridBound21 runBound21

namespace Bound21
def rule := Lift.literal 179 [5, 12, 19, 26, 33, 39, 41, 43, 46, 48, 49, 54, 55, 56, 57, 58, 59, 60, 69, 76, 83]
def split : Second.Split 5 := ⟨0,3,3,2,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065000001002003004005006000001002003004005006000001002003004005006007008000000000000000000000001002003004000000001000001002000001000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[5, 12, 19, 26, 33, 39, 41, 43, 46, 48, 49, 54, 55, 56, 57, 58, 59, 60, 69, 76, 83]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=179) (rs:=[5, 12, 19, 26, 33, 39, 41, 43, 46, 48, 49, 54, 55, 56, 57, 58, 59, 60, 69, 76, 83]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 5864 (start 18) gridBound21 := runBound21

theorem grid : Lift.gate 180 22 18 frame split 31661
    (Carrier.stop 180 schedule gridBound21) = true := by decide +kernel

theorem entered : Lift.Entry rule 31661 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-14,-22,38,38⟩ 90 18 31661
    (Carrier.stop 180 schedule gridBound21) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31661 ≤ 90 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 90 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 90 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31661 frame ∧
      Highway (fun i => orbit v (31661+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=90) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound21
