import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound68 190 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b000001002003004005006007008009000001002000001000001002000001002000000000000001000001000001002003004005006000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 15 "" 16384 2028
#last_grid gridBound68 runBound68

namespace Bound68
def rule := Lift.literal 189 [7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 63, 65, 66, 67, 68, 71, 74, 76, 79, 89]
def split : Second.Split 7 := ⟨3,3,3,1,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b000001002003004005006007008009000001002000001000001002000001002000000000000001000001000001002003004005006000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 63, 65, 66, 67, 68, 71, 74, 76, 79, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=189) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 63, 65, 66, 67, 68, 71, 74, 76, 79, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 2028 (start 15) gridBound68 := runBound68

theorem grid : Lift.gate 190 13 15 frame split 16125
    (Carrier.stop 190 schedule gridBound68) = true := by decide +kernel

theorem entered : Lift.Entry rule 16125 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-15,25,32⟩ 95 15 16125
    (Carrier.stop 190 schedule gridBound68) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16125 ≤ 95 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 95 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 95 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16125 frame ∧
      Highway (fun i => orbit v (16125+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=95) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound68
