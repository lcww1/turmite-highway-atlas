import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound79 212 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b000001002003004005006007008009000001002003004005006007000001002000001002003004000001000000000000001002003004005006000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 23 "" 16384 3200
#last_grid gridBound79 runBound79

namespace Bound79
def rule := Lift.literal 211 [8, 18, 28, 38, 48, 58, 65, 66, 67, 68, 70, 75, 78, 86, 96]
def split : Second.Split 8 := ⟨1,1,7,4,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,2),.west⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b000001002003004005006007008009000001002003004005006007000001002000001002003004000001000000000000001002003004005006000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[8, 18, 28, 38, 48, 58, 65, 66, 67, 68, 70, 75, 78, 86, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=211) (rs:=[8, 18, 28, 38, 48, 58, 65, 66, 67, 68, 70, 75, 78, 86, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 3200 (start 23) gridBound79 := runBound79

theorem grid : Lift.gate 212 25 23 frame split 31120
    (Carrier.stop 212 schedule gridBound79) = true := by decide +kernel

theorem entered : Lift.Entry rule 31120 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-23,41,39⟩ 106 23 31120
    (Carrier.stop 212 schedule gridBound79) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31120 ≤ 106 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 106 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 106 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31120 frame ∧
      Highway (fun i => orbit v (31120+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=106) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound79
