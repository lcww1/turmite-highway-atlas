import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound47 182 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063000001002003004005006007000000001002003004000000000001002003000001000000001002000001002003004000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1843
#last_grid gridBound47 runBound47

namespace Bound47
def rule := Lift.literal 181 [7, 16, 25, 34, 43, 51, 52, 53, 58, 63, 66, 67, 69, 73, 74, 75, 80, 81, 89]
def split : Second.Split 7 := ⟨0,5,7,4,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063000001002003004005006007000000001002003004000000000001002003000001000000001002000001002003004000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 63, 66, 67, 69, 73, 74, 75, 80, 81, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=181) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 63, 66, 67, 69, 73, 74, 75, 80, 81, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 1843 (start 11) gridBound47 := runBound47

theorem grid : Lift.gate 182 13 11 frame split 16131
    (Carrier.stop 182 schedule gridBound47) = true := by decide +kernel

theorem entered : Lift.Entry rule 16131 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-18,30,32⟩ 91 11 16131
    (Carrier.stop 182 schedule gridBound47) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16131 ≤ 91 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 91 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 91 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16131 frame ∧
      Highway (fun i => orbit v (16131+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=91) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound47
