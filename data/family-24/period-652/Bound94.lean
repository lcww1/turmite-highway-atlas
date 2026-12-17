import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound94 226 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b07c07d000001002003004005006007008000001002003004005006007008000001002003004005006007008000000000000001002003000000000001000001000000000001002000000001000000000000001002000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1710
#last_grid gridBound94 runBound94

namespace Bound94
def rule := Lift.literal 225 [7, 16, 25, 34, 43, 51, 52, 53, 56, 57, 58, 59, 61, 62, 65, 66, 67, 69, 71, 72, 73, 77, 78, 79, 80, 89, 98, 107]
def split : Second.Split 7 := ⟨3,0,1,1,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b07c07d000001002003004005006007008000001002003004005006007008000001002003004005006007008000000000000001002003000000000001000001000000000001002000000001000000000000001002000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 56, 57, 58, 59, 61, 62, 65, 66, 67, 69, 71, 72, 73, 77, 78, 79, 80, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=225) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 56, 57, 58, 59, 61, 62, 65, 66, 67, 69, 71, 72, 73, 77, 78, 79, 80, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 1710 (start 11) gridBound94 := runBound94

theorem grid : Lift.gate 226 18 11 frame split 13262
    (Carrier.stop 226 schedule gridBound94) = true := by decide +kernel

theorem entered : Lift.Entry rule 13262 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-13,28,27⟩ 113 11 13262
    (Carrier.stop 226 schedule gridBound94) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13262 ≤ 113 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 113 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 113 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13262 frame ∧
      Highway (fun i => orbit v (13262+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=113) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound94
