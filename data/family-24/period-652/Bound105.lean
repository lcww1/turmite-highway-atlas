import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound105 224 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b000001002003004005006007008000001002003004005006007008000001002003004005006007000000001002003000000000000001002000000000001002000001000001000001000001002000000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 14 "" 16384 2431
#last_grid gridBound105 runBound105

namespace Bound105
def rule := Lift.literal 223 [7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 63, 65, 68, 69, 70, 73, 74, 75, 76, 80, 81, 89, 98, 107]
def split : Second.Split 7 := ⟨2,4,6,2,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b000001002003004005006007008000001002003004005006007008000001002003004005006007000000001002003000000000000001002000000000001002000001000001000001000001002000000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 63, 65, 68, 69, 70, 73, 74, 75, 76, 80, 81, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=223) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 63, 65, 68, 69, 70, 73, 74, 75, 76, 80, 81, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 2431 (start 14) gridBound105 := runBound105

theorem grid : Lift.gate 224 21 14 frame split 18456
    (Carrier.stop 224 schedule gridBound105) = true := by decide +kernel

theorem entered : Lift.Entry rule 18456 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-10,-15,30,29⟩ 112 14 18456
    (Carrier.stop 224 schedule gridBound105) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18456 ≤ 112 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 112 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 112 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18456 frame ∧
      Highway (fun i => orbit v (18456+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=112) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound105
