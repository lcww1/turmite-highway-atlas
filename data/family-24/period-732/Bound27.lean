import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound27 216 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008009000001002003004005006007008000001002003000000001002003000001002000001000000001002003004005000000001000001000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 2261
#last_grid gridBound27 runBound27

namespace Bound27
def rule := Lift.literal 215 [8, 18, 28, 38, 48, 57, 58, 61, 63, 65, 66, 72, 73, 75, 78, 82, 83, 87, 96, 106]
def split : Second.Split 8 := ⟨0,3,0,5,3,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,11),.west⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008009000001002003004005006007008000001002003000000001002003000001002000001000000001002003004005000000001000001000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 63, 65, 66, 72, 73, 75, 78, 82, 83, 87, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=215) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 63, 65, 66, 72, 73, 75, 78, 82, 83, 87, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 2261 (start 15) gridBound27 := runBound27

theorem grid : Lift.gate 216 15 15 frame split 19922
    (Carrier.stop 216 schedule gridBound27) = true := by decide +kernel

theorem entered : Lift.Entry rule 19922 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-16,31,31⟩ 108 15 19922
    (Carrier.stop 216 schedule gridBound27) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19922 ≤ 108 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 108 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 108 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19922 frame ∧
      Highway (fun i => orbit v (19922+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=108) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound27
