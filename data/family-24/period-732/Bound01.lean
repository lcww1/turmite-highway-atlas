import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound01 212 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b000001002003004005006007008000001000000000001000000001002003004000001002003000001002000001000001002003000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 12 "" 16384 1979
#last_grid gridBound01 runBound01

namespace Bound01
def rule := Lift.literal 211 [8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 66, 68, 71, 75, 80, 81, 83, 84, 85, 87, 96]
def split : Second.Split 8 := ⟨5,6,7,0,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b000001002003004005006007008000001000000000001000000001002003004000001002003000001002000001000001002003000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 66, 68, 71, 75, 80, 81, 83, 84, 85, 87, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=211) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 66, 68, 71, 75, 80, 81, 83, 84, 85, 87, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 1979 (start 12) gridBound01 := runBound01

theorem grid : Lift.gate 212 21 12 frame split 19104
    (Carrier.stop 212 schedule gridBound01) = true := by decide +kernel

theorem entered : Lift.Entry rule 19104 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-8,-15,30,31⟩ 106 12 19104
    (Carrier.stop 212 schedule gridBound01) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19104 ≤ 106 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 106 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 106 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19104 frame ∧
      Highway (fun i => orbit v (19104+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=106) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound01
