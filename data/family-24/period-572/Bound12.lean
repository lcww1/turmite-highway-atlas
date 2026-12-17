import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound12 156 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a000001000001002003000000000001002003004005006000000000001000001002003000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 1725
#last_grid gridBound12 runBound12

namespace Bound12
def rule := Lift.literal 155 [6, 14, 22, 30, 38, 45, 46, 48, 52, 54, 55, 56, 63, 64, 65, 69, 71]
def split : Second.Split 6 := ⟨3,3,1,0,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,16),.north⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a000001000001002003000000000001002003004005006000000000001000001002003000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 156 schedule :=
  Lift.checked (k:=155) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 52, 54, 55, 56, 63, 64, 65, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=155) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 52, 54, 55, 56, 63, 64, 65, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 156 schedule 1725 (start 20) gridBound12 := runBound12

theorem grid : Lift.gate 156 13 20 frame split 13325
    (Carrier.stop 156 schedule gridBound12) = true := by decide +kernel

theorem entered : Lift.Entry rule 13325 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-16,-12,28,30⟩ 78 20 13325
    (Carrier.stop 156 schedule gridBound12) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13325 ≤ 78 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 78 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 78 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13325 frame ∧
      Highway (fun i => orbit v (13325+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=78) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound12
