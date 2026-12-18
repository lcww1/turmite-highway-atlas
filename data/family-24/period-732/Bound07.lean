import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound07 190 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070000000000000001000001002000001000000001000000001002003004000000001000000000001002003000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 14 "" 16384 2879
#last_grid gridBound07 runBound07

namespace Bound07
def rule := Lift.literal 189 [8, 18, 28, 38, 48, 57, 61, 62, 63, 65, 66, 71, 72, 74, 75, 77, 80, 82, 83, 84, 85]
def split : Second.Split 8 := ⟨0,0,7,5,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(29,6),.north⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070000000000000001000001002000001000000001000000001002003004000000001000000000001002003000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[8, 18, 28, 38, 48, 57, 61, 62, 63, 65, 66, 71, 72, 74, 75, 77, 80, 82, 83, 84, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=189) (rs:=[8, 18, 28, 38, 48, 57, 61, 62, 63, 65, 66, 71, 72, 74, 75, 77, 80, 82, 83, 84, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 2879 (start 14) gridBound07 := runBound07

theorem grid : Lift.gate 190 23 14 frame split 27569
    (Carrier.stop 190 schedule gridBound07) = true := by decide +kernel

theorem entered : Lift.Entry rule 27569 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-10,-13,43,31⟩ 95 14 27569
    (Carrier.stop 190 schedule gridBound07) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27569 ≤ 95 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 95 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 95 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27569 frame ∧
      Highway (fun i => orbit v (27569+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=95) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound07
