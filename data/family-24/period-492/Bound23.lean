import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound23 176 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061000001002003004005006000001002003004005006000001002003004005000001002000000001002003000001002000001002003000000000000001002003000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 21 "" 16384 5763
#last_grid gridBound23 runBound23

namespace Bound23
def rule := Lift.literal 175 [5, 12, 19, 26, 33, 40, 41, 45, 46, 47, 48, 52, 55, 59, 60, 63, 69, 76, 83]
def split : Second.Split 5 := ⟨0,3,5,2,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-28),.east⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061000001002003004005006000001002003004005006000001002003004005000001002000000001002003000001002000001002003000000000000001002003000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[5, 12, 19, 26, 33, 40, 41, 45, 46, 47, 48, 52, 55, 59, 60, 63, 69, 76, 83]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=175) (rs:=[5, 12, 19, 26, 33, 40, 41, 45, 46, 47, 48, 52, 55, 59, 60, 63, 69, 76, 83]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 5763 (start 21) gridBound23 := runBound23

theorem grid : Lift.gate 176 14 21 frame split 33024
    (Carrier.stop 176 schedule gridBound23) = true := by decide +kernel

theorem entered : Lift.Entry rule 33024 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-30,33,50⟩ 88 21 33024
    (Carrier.stop 176 schedule gridBound23) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33024 ≤ 88 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 88 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 88 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33024 frame ∧
      Highway (fun i => orbit v (33024+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=88) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound23
