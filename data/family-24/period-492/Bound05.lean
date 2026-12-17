import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound05 196 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006007000001000001002003000000001000001000000001000001000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 21 "" 16384 9888
#last_grid gridBound05 runBound05

namespace Bound05
def rule := Lift.literal 195 [5, 12, 19, 26, 33, 39, 42, 44, 45, 47, 49, 50, 52, 54, 55, 59, 61, 69, 76, 83, 90, 97]
def split : Second.Split 5 := ⟨0,0,5,2,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(49,3),.east⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006007000001000001002003000000001000001000000001000001000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 47, 49, 50, 52, 54, 55, 59, 61, 69, 76, 83, 90, 97]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=195) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 47, 49, 50, 52, 54, 55, 59, 61, 69, 76, 83, 90, 97]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 9888 (start 21) gridBound05 := runBound05

theorem grid : Lift.gate 196 31 21 frame split 57426
    (Carrier.stop 196 schedule gridBound05) = true := by decide +kernel

theorem entered : Lift.Entry rule 57426 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-16,68,49⟩ 98 21 57426
    (Carrier.stop 196 schedule gridBound05) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57426 ≤ 98 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 98 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 98 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57426 frame ∧
      Highway (fun i => orbit v (57426+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=98) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound05
