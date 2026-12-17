import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound02 218 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008000001002003004005006007008000001002003004005006007000001000000001002000000001002000000001002003000001002003000001000001002000001000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 14 "" 16384 1584
#last_grid gridBound02 runBound02

namespace Bound02
def rule := Lift.literal 217 [7, 16, 25, 34, 43, 51, 52, 55, 57, 60, 62, 66, 70, 71, 74, 75, 78, 79, 81, 89, 98, 107]
def split : Second.Split 7 := ⟨4,5,5,0,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008000001002003004005006007008000001002003004005006007000001000000001002000000001002000000001002003000001002003000001000001002000001000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 57, 60, 62, 66, 70, 71, 74, 75, 78, 79, 81, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=217) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 57, 60, 62, 66, 70, 71, 74, 75, 78, 79, 81, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 1584 (start 14) gridBound02 := runBound02

theorem grid : Lift.gate 218 13 14 frame split 11849
    (Carrier.stop 218 schedule gridBound02) = true := by decide +kernel

theorem entered : Lift.Entry rule 11849 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-10,-13,22,23⟩ 109 14 11849
    (Carrier.stop 218 schedule gridBound02) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 11849 ≤ 109 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 109 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 109 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 11849 frame ∧
      Highway (fun i => orbit v (11849+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=109) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound02
