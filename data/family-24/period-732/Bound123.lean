import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound123 186 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b000001000000001000000000000000001000000001002003004000000000000000000001002000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 14 "" 16384 3507
#last_grid gridBound123 runBound123

namespace Bound123
def rule := Lift.literal 185 [8, 18, 28, 38, 48, 57, 58, 61, 64, 65, 66, 67, 68, 69, 74, 75, 77, 78, 79, 80, 81, 83, 84, 86]
def split : Second.Split 8 := ⟨4,0,2,1,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,17),.west⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b000001000000001000000000000000001000000001002003004000000000000000000001002000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 64, 65, 66, 67, 68, 69, 74, 75, 77, 78, 79, 80, 81, 83, 84, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=185) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 64, 65, 66, 67, 68, 69, 74, 75, 77, 78, 79, 80, 81, 83, 84, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 3507 (start 14) gridBound123 := runBound123

theorem grid : Lift.gate 186 15 14 frame split 30246
    (Carrier.stop 186 schedule gridBound123) = true := by decide +kernel

theorem entered : Lift.Entry rule 30246 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-10,-21,33,42⟩ 93 14 30246
    (Carrier.stop 186 schedule gridBound123) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30246 ≤ 93 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 93 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 93 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30246 frame ∧
      Highway (fun i => orbit v (30246+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=93) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound123
