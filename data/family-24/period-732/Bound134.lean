import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound134 192 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070000001000000001000001002000001000001000000001000001000001002003000001002003004005000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 2446
#last_grid gridBound134 runBound134

namespace Bound134
def rule := Lift.literal 191 [8, 18, 28, 38, 48, 57, 60, 66, 70, 72, 74, 75, 77, 79, 82, 84, 85, 87]
def split : Second.Split 8 := ⟨3,6,0,2,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,19),.north⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070000001000000001000001002000001000001000000001000001000001002003000001002003004005000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[8, 18, 28, 38, 48, 57, 60, 66, 70, 72, 74, 75, 77, 79, 82, 84, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=191) (rs:=[8, 18, 28, 38, 48, 57, 60, 66, 70, 72, 74, 75, 77, 79, 82, 84, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 2446 (start 18) gridBound134 := runBound134

theorem grid : Lift.gate 192 13 18 frame split 23655
    (Carrier.stop 192 schedule gridBound134) = true := by decide +kernel

theorem entered : Lift.Entry rule 23655 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-14,-9,32,30⟩ 96 18 23655
    (Carrier.stop 192 schedule gridBound134) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23655 ≤ 96 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 96 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 96 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23655 frame ∧
      Highway (fun i => orbit v (23655+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=96) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound134
