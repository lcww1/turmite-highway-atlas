import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound06 226 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b07c07d07e07f000001002003004005006007008009000001002003004005006007008009000000001000000001002000000001000000000001002003004005000000001000000001000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 22 "" 16384 4193
#last_grid gridBound06 runBound06

namespace Bound06
def rule := Lift.literal 225 [8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 64, 65, 67, 68, 74, 75, 76, 78, 79, 82, 83, 85, 86, 96, 106]
def split : Second.Split 8 := ⟨5,6,2,0,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-21),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b07c07d07e07f000001002003004005006007008009000001002003004005006007008009000000001000000001002000000001000000000001002003004005000000001000000001000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 64, 65, 67, 68, 74, 75, 76, 78, 79, 82, 83, 85, 86, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=225) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 64, 65, 67, 68, 74, 75, 76, 78, 79, 82, 83, 85, 86, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 4193 (start 22) gridBound06 := runBound06

theorem grid : Lift.gate 226 13 22 frame split 31419
    (Carrier.stop 226 schedule gridBound06) = true := by decide +kernel

theorem entered : Lift.Entry rule 31419 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-22,36,34⟩ 113 22 31419
    (Carrier.stop 226 schedule gridBound06) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31419 ≤ 113 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 113 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 113 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31419 frame ∧
      Highway (fun i => orbit v (31419+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=113) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound06
