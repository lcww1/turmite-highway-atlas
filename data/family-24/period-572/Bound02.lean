import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound02 156 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000000000000001000000000000001002000001000001000000000001000001002000000001000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 17 "" 16384 1963
#last_grid gridBound02 runBound02

namespace Bound02
def rule := Lift.literal 155 [6, 14, 22, 30, 38, 46, 47, 49, 50, 53, 55, 56, 57, 59, 61, 64, 65, 66, 67, 69, 70, 71, 72]
def split : Second.Split 6 := ⟨0,0,2,3,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000000000000001000000000000001002000001000001000000000001000001002000000001000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 156 schedule :=
  Lift.checked (k:=155) (rs:=[6, 14, 22, 30, 38, 46, 47, 49, 50, 53, 55, 56, 57, 59, 61, 64, 65, 66, 67, 69, 70, 71, 72]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=155) (rs:=[6, 14, 22, 30, 38, 46, 47, 49, 50, 53, 55, 56, 57, 59, 61, 64, 65, 66, 67, 69, 70, 71, 72]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 156 schedule 1963 (start 17) gridBound02 := runBound02

theorem grid : Lift.gate 156 14 17 frame split 15107
    (Carrier.stop 156 schedule gridBound02) = true := by decide +kernel

theorem entered : Lift.Entry rule 15107 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-17,29,33⟩ 78 17 15107
    (Carrier.stop 156 schedule gridBound02) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15107 ≤ 78 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 78 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 78 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15107 frame ∧
      Highway (fun i => orbit v (15107+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=78) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound02
