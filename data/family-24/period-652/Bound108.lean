import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound108 216 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002000001000001002000001000000000001002000000001002000000001002003000001000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 15 "" 16384 3310
#last_grid gridBound108 runBound108

namespace Bound108
def rule := Lift.literal 215 [7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 60, 61, 64, 65, 68, 69, 70, 72, 75, 77, 80, 89, 98, 107]
def split : Second.Split 7 := ⟨2,1,4,2,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002000001000001002000001000000000001002000000001002000000001002003000001000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 60, 61, 64, 65, 68, 69, 70, 72, 75, 77, 80, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=215) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 60, 61, 64, 65, 68, 69, 70, 72, 75, 77, 80, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 3310 (start 15) gridBound108 := runBound108

theorem grid : Lift.gate 216 13 15 frame split 22225
    (Carrier.stop 216 schedule gridBound108) = true := by decide +kernel

theorem entered : Lift.Entry rule 22225 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-19,29,32⟩ 108 15 22225
    (Carrier.stop 216 schedule gridBound108) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22225 ≤ 108 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 108 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 108 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22225 frame ∧
      Highway (fun i => orbit v (22225+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=108) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound108
