import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound09 174 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f000001002000000000001002003000000000001002000000000000000000001002003004000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1303
#last_grid gridBound09 runBound09

namespace Bound09
def rule := Lift.literal 173 [8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 67, 68, 69, 70, 71, 72, 75, 76, 77, 81, 82, 83, 86]
def split : Second.Split 8 := ⟨5,5,8,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f000001002000000000001002003000000000001002000000000000000000001002003004000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 67, 68, 69, 70, 71, 72, 75, 76, 77, 81, 82, 83, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=173) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 67, 68, 69, 70, 71, 72, 75, 76, 77, 81, 82, 83, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 1303 (start 11) gridBound09 := runBound09

theorem grid : Lift.gate 174 13 11 frame split 11759
    (Carrier.stop 174 schedule gridBound09) = true := by decide +kernel

theorem entered : Lift.Entry rule 11759 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-18,25,26⟩ 87 11 11759
    (Carrier.stop 174 schedule gridBound09) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 11759 ≤ 87 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 87 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 87 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 11759 frame ∧
      Highway (fun i => orbit v (11759+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=87) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound09
