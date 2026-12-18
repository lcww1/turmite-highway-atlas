import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound00 216 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008009000001002003004005006007008000000000000001000000000001000001000000001000000000001002003000001000001000001002003004000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 25 "" 16384 3502
#last_grid gridBound00 runBound00

namespace Bound00
def rule := Lift.literal 215 [8, 18, 28, 38, 48, 58, 63, 65, 67, 71, 72, 73, 75, 76, 78, 80, 81, 82, 84, 85, 86, 87, 96, 106]
def split : Second.Split 8 := ⟨5,6,8,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,13),.north⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008009000001002003004005006007008000000000000001000000000001000001000000001000000000001002003000001000001000001002003004000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[8, 18, 28, 38, 48, 58, 63, 65, 67, 71, 72, 73, 75, 76, 78, 80, 81, 82, 84, 85, 86, 87, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=215) (rs:=[8, 18, 28, 38, 48, 58, 63, 65, 67, 71, 72, 73, 75, 76, 78, 80, 81, 82, 84, 85, 86, 87, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 3502 (start 25) gridBound00 := runBound00

theorem grid : Lift.gate 216 20 25 frame split 29995
    (Carrier.stop 216 schedule gridBound00) = true := by decide +kernel

theorem entered : Lift.Entry rule 29995 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-21,-13,36,35⟩ 108 25 29995
    (Carrier.stop 216 schedule gridBound00) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29995 ≤ 108 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 108 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 108 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29995 frame ∧
      Highway (fun i => orbit v (29995+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=108) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound00
