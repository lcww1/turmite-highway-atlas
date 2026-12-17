import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound95 214 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a000001002003004005006007008000001002003004005006007008009000000001000001002000001002003004005000000000000001000000000001000000001002000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 21 "" 16384 3621
#last_grid gridBound95 runBound95

namespace Bound95
def rule := Lift.literal 213 [7, 16, 25, 34, 43, 52, 54, 57, 58, 60, 61, 62, 64, 65, 66, 67, 73, 76, 78, 79, 89, 98]
def split : Second.Split 7 := ⟨3,0,0,1,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,14),.north⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a000001002003004005006007008000001002003004005006007008009000000001000001002000001002003004005000000000000001000000000001000000001002000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[7, 16, 25, 34, 43, 52, 54, 57, 58, 60, 61, 62, 64, 65, 66, 67, 73, 76, 78, 79, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=213) (rs:=[7, 16, 25, 34, 43, 52, 54, 57, 58, 60, 61, 62, 64, 65, 66, 67, 73, 76, 78, 79, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 3621 (start 21) gridBound95 := runBound95

theorem grid : Lift.gate 214 17 21 frame split 25973
    (Carrier.stop 214 schedule gridBound95) = true := by decide +kernel

theorem entered : Lift.Entry rule 25973 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-14,34,34⟩ 107 21 25973
    (Carrier.stop 214 schedule gridBound95) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25973 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 107 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25973 frame ∧
      Highway (fun i => orbit v (25973+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound95
