import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound00 166 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b000000001002000000000000000000000001002000000000001000000001000001000000001002003000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1303
#last_grid gridBound00 runBound00

namespace Bound00
def rule := Lift.literal 165 [7, 16, 25, 34, 43, 51, 52, 54, 58, 59, 61, 63, 64, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 80, 81]
def split : Second.Split 7 := ⟨4,5,7,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b000000001002000000000000000000000001002000000000001000000001000001000000001002003000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 58, 59, 61, 63, 64, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=165) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 58, 59, 61, 63, 64, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 1303 (start 11) gridBound00 := runBound00

theorem grid : Lift.gate 166 13 11 frame split 11139
    (Carrier.stop 166 schedule gridBound00) = true := by decide +kernel

theorem entered : Lift.Entry rule 11139 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 83 11 11139
    (Carrier.stop 166 schedule gridBound00) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 11139 ≤ 83 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 83 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 83 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 11139 frame ∧
      Highway (fun i => orbit v (11139+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=83) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound00
