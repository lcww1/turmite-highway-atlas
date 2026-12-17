import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound39 194 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f000001002003004005006007008000001002000000000000001000001000000001000001002003000001002000001002003004000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1673
#last_grid gridBound39 runBound39

namespace Bound39
def rule := Lift.literal 193 [7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 60, 63, 67, 69, 70, 72, 74, 75, 76, 77, 80, 89]
def split : Second.Split 7 := ⟨0,4,7,4,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f000001002003004005006007008000001002000000000000001000001000000001000001002003000001002000001002003004000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 60, 63, 67, 69, 70, 72, 74, 75, 76, 77, 80, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=193) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 60, 63, 67, 69, 70, 72, 74, 75, 76, 77, 80, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 1673 (start 11) gridBound39 := runBound39

theorem grid : Lift.gate 194 13 11 frame split 13655
    (Carrier.stop 194 schedule gridBound39) = true := by decide +kernel

theorem entered : Lift.Entry rule 13655 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-20,23,28⟩ 97 11 13655
    (Carrier.stop 194 schedule gridBound39) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13655 ≤ 97 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 97 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 97 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13655 frame ∧
      Highway (fun i => orbit v (13655+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=97) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound39
