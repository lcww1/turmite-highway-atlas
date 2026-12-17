import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound04 212 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076077078000001002003004005006007008000001002003004005006007008009000000001002003004005006007000000001002003000001000001000000001000000000000001000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 22 "" 16384 8898
#last_grid gridBound04 runBound04

namespace Bound04
def rule := Lift.literal 211 [7, 16, 25, 34, 43, 51, 53, 55, 56, 57, 58, 60, 61, 63, 65, 69, 70, 78, 79, 89, 98]
def split : Second.Split 7 := ⟨4,5,3,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-14),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076077078000001002003004005006007008000001002003004005006007008009000000001002003004005006007000000001002003000001000001000000001000000000000001000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[7, 16, 25, 34, 43, 51, 53, 55, 56, 57, 58, 60, 61, 63, 65, 69, 70, 78, 79, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=211) (rs:=[7, 16, 25, 34, 43, 51, 53, 55, 56, 57, 58, 60, 61, 63, 65, 69, 70, 78, 79, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 8898 (start 22) gridBound04 := runBound04

theorem grid : Lift.gate 212 13 22 frame split 56265
    (Carrier.stop 212 schedule gridBound04) = true := by decide +kernel

theorem entered : Lift.Entry rule 56265 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-15,49,44⟩ 106 22 56265
    (Carrier.stop 212 schedule gridBound04) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56265 ≤ 106 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 106 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 106 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56265 frame ∧
      Highway (fun i => orbit v (56265+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=106) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound04
