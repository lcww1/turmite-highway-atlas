import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound90 180 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061000001002003004005006007000001000001002003004000000001002003000000000001000000000001000001002003004005006000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 15 "" 16384 2145
#last_grid gridBound90 runBound90

namespace Bound90
def rule := Lift.literal 179 [7, 16, 25, 34, 43, 51, 54, 61, 63, 64, 65, 67, 68, 69, 73, 74, 79, 81, 89]
def split : Second.Split 7 := ⟨1,5,2,3,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061000001002003004005006007000001000001002003004000000001002003000000000001000000000001000001002003004005006000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[7, 16, 25, 34, 43, 51, 54, 61, 63, 64, 65, 67, 68, 69, 73, 74, 79, 81, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=179) (rs:=[7, 16, 25, 34, 43, 51, 54, 61, 63, 64, 65, 67, 68, 69, 73, 74, 79, 81, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 2145 (start 15) gridBound90 := runBound90

theorem grid : Lift.gate 180 13 15 frame split 17847
    (Carrier.stop 180 schedule gridBound90) = true := by decide +kernel

theorem entered : Lift.Entry rule 17847 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-12,29,27⟩ 90 15 17847
    (Carrier.stop 180 schedule gridBound90) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17847 ≤ 90 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 90 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 90 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17847 frame ∧
      Highway (fun i => orbit v (17847+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=90) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound90
