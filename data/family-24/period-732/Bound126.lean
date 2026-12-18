import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound126 190 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e000001000000001000000000000000000001002003000001000001002003000000001000001002003004000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 17 "" 16384 2763
#last_grid gridBound126 runBound126

namespace Bound126
def rule := Lift.literal 189 [8, 18, 28, 38, 48, 57, 58, 59, 64, 66, 67, 71, 73, 77, 78, 79, 80, 81, 82, 84, 85, 87]
def split : Second.Split 8 := ⟨3,6,8,2,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e000001000000001000000000000000000001002003000001000001002003000000001000001002003004000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 64, 66, 67, 71, 73, 77, 78, 79, 80, 81, 82, 84, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=189) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 64, 66, 67, 71, 73, 77, 78, 79, 80, 81, 82, 84, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 2763 (start 17) gridBound126 := runBound126

theorem grid : Lift.gate 190 13 17 frame split 23643
    (Carrier.stop 190 schedule gridBound126) = true := by decide +kernel

theorem entered : Lift.Entry rule 23643 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-18,32,31⟩ 95 17 23643
    (Carrier.stop 190 schedule gridBound126) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23643 ≤ 95 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 95 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 95 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23643 frame ∧
      Highway (fun i => orbit v (23643+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=95) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound126
