import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound112 208 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076077000001002003004005006007008009000001000001002003000000000001002003004005006007000001002000001002000001002003000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1258
#last_grid gridBound112 runBound112

namespace Bound112
def rule := Lift.literal 207 [8, 18, 28, 38, 48, 57, 58, 60, 64, 67, 70, 78, 79, 80, 84, 86, 96]
def split : Second.Split 8 := ⟨4,1,4,1,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076077000001002003004005006007008009000001000001002003000000000001002003004005006007000001002000001002000001002003000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 64, 67, 70, 78, 79, 80, 84, 86, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=207) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 64, 67, 70, 78, 79, 80, 84, 86, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 1258 (start 11) gridBound112 := runBound112

theorem grid : Lift.gate 208 13 11 frame split 12661
    (Carrier.stop 208 schedule gridBound112) = true := by decide +kernel

theorem entered : Lift.Entry rule 12661 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-15,23,22⟩ 104 11 12661
    (Carrier.stop 208 schedule gridBound112) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12661 ≤ 104 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 104 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 104 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12661 frame ∧
      Highway (fun i => orbit v (12661+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=104) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound112
