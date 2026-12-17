import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound85 218 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008000001002003004005006007008000001002003004005006007008000001000000001000001000000001000000000001000000001002003004005006007008000000000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 23 "" 16384 3960
#last_grid gridBound85 runBound85

namespace Bound85
def rule := Lift.literal 217 [7, 16, 25, 34, 43, 52, 53, 54, 55, 56, 65, 66, 68, 69, 70, 72, 73, 75, 77, 78, 80, 89, 98, 107]
def split : Second.Split 7 := ⟨3,1,2,1,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,17),.north⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008000001002003004005006007008000001002003004005006007008000001000000001000001000000001000000000001000000001002003004005006007008000000000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 55, 56, 65, 66, 68, 69, 70, 72, 73, 75, 77, 78, 80, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=217) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 55, 56, 65, 66, 68, 69, 70, 72, 73, 75, 77, 78, 80, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 3960 (start 23) gridBound85 := runBound85

theorem grid : Lift.gate 218 13 23 frame split 28543
    (Carrier.stop 218 schedule gridBound85) = true := by decide +kernel

theorem entered : Lift.Entry rule 28543 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-17,35,36⟩ 109 23 28543
    (Carrier.stop 218 schedule gridBound85) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28543 ≤ 109 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 109 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 109 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28543 frame ∧
      Highway (fun i => orbit v (28543+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=109) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound85
