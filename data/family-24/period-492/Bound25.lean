import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound25 174 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f000001002003004005006000001002003004005006000001002003004005006007000001002000001002000000000001002000001002003004005006007000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 25 "" 16384 8404
#last_grid gridBound25 runBound25

namespace Bound25
def rule := Lift.literal 173 [5, 12, 19, 26, 33, 41, 42, 50, 53, 54, 55, 58, 61, 69, 76, 83]
def split : Second.Split 5 := ⟨1,3,4,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,-2),.west⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f000001002003004005006000001002003004005006000001002003004005006007000001002000001002000000000001002000001002003004005006007000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[5, 12, 19, 26, 33, 41, 42, 50, 53, 54, 55, 58, 61, 69, 76, 83]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=173) (rs:=[5, 12, 19, 26, 33, 41, 42, 50, 53, 54, 55, 58, 61, 69, 76, 83]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 8404 (start 25) gridBound25 := runBound25

theorem grid : Lift.gate 174 40 25 frame split 56852
    (Carrier.stop 174 schedule gridBound25) = true := by decide +kernel

theorem entered : Lift.Entry rule 56852 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-21,-21,55,48⟩ 87 25 56852
    (Carrier.stop 174 schedule gridBound25) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56852 ≤ 87 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 87 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 87 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56852 frame ∧
      Highway (fun i => orbit v (56852+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=87) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound25
