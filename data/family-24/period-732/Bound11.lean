import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound11 184 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706800000000100000100200300400500600700800900a00b000000000000000001002003004005000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 1464
#last_grid gridBound11 runBound11

namespace Bound11
def rule := Lift.literal 183 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 68, 69, 70, 71, 72, 84, 86, 87]
def split : Second.Split 8 := ⟨5,5,6,0,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706800000000100000100200300400500600700800900a00b000000000000000001002003004005000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 68, 69, 70, 71, 72, 84, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=183) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 68, 69, 70, 71, 72, 84, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 1464 (start 15) gridBound11 := runBound11

theorem grid : Lift.gate 184 13 15 frame split 12801
    (Carrier.stop 184 schedule gridBound11) = true := by decide +kernel

theorem entered : Lift.Entry rule 12801 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-17,25,26⟩ 92 15 12801
    (Carrier.stop 184 schedule gridBound11) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12801 ≤ 92 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 92 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 92 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12801 frame ∧
      Highway (fun i => orbit v (12801+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=92) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound11
