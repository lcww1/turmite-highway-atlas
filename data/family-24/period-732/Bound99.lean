import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound99 182 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606700000000100000000100200000000100000100000000000100200000100200000100200300400000000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 30 "" 16384 2141
#last_grid gridBound99 runBound99

namespace Bound99
def rule := Lift.literal 181 [8, 18, 28, 38, 48, 59, 60, 61, 66, 69, 72, 73, 74, 76, 78, 79, 82, 83, 85, 86]
def split : Second.Split 8 := ⟨4,2,8,1,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,5),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606700000000100000000100200000000100000100000000000100200000100200000100200300400000000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[8, 18, 28, 38, 48, 59, 60, 61, 66, 69, 72, 73, 74, 76, 78, 79, 82, 83, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=181) (rs:=[8, 18, 28, 38, 48, 59, 60, 61, 66, 69, 72, 73, 74, 76, 78, 79, 82, 83, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 2141 (start 30) gridBound99 := runBound99

theorem grid : Lift.gate 182 24 30 frame split 20511
    (Carrier.stop 182 schedule gridBound99) = true := by decide +kernel

theorem entered : Lift.Entry rule 20511 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-26,-7,33,28⟩ 91 30 20511
    (Carrier.stop 182 schedule gridBound99) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20511 ≤ 91 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 91 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 91 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20511 frame ∧
      Highway (fun i => orbit v (20511+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=91) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound99
