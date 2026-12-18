import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound159 226 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b07c07d07e07f000001002003004005006007008009000001002003004005006007008000000001002000000001002003000001000000001002000000001000001002003000000001002003004000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 14 "" 16384 1341
#last_grid gridBound159 runBound159

namespace Bound159
def rule := Lift.literal 225 [8, 18, 28, 38, 48, 57, 59, 64, 65, 69, 71, 72, 75, 76, 78, 82, 83, 86, 87, 96, 106]
def split : Second.Split 8 := ⟨3,3,2,2,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b07c07d07e07f000001002003004005006007008009000001002003004005006007008000000001002000000001002003000001000000001002000000001000001002003000000001002003004000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[8, 18, 28, 38, 48, 57, 59, 64, 65, 69, 71, 72, 75, 76, 78, 82, 83, 86, 87, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=225) (rs:=[8, 18, 28, 38, 48, 57, 59, 64, 65, 69, 71, 72, 75, 76, 78, 82, 83, 86, 87, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 1341 (start 14) gridBound159 := runBound159

theorem grid : Lift.gate 226 13 14 frame split 13147
    (Carrier.stop 226 schedule gridBound159) = true := by decide +kernel

theorem entered : Lift.Entry rule 13147 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-10,-12,22,24⟩ 113 14 13147
    (Carrier.stop 226 schedule gridBound159) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13147 ≤ 113 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 113 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 113 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13147 frame ∧
      Highway (fun i => orbit v (13147+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=113) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound159
