import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound62 206 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008009000001000000000000000000001000000001000001000000001000000001002000001000000000000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 19 "" 16384 3641
#last_grid gridBound62 runBound62

namespace Bound62
def rule := Lift.literal 205 [8, 18, 28, 38, 48, 57, 60, 61, 62, 63, 65, 68, 69, 71, 72, 74, 76, 77, 79, 80, 81, 82, 83, 84, 86, 96]
def split : Second.Split 8 := ⟨0,6,8,5,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008009000001000000000000000000001000000001000001000000001000000001002000001000000000000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[8, 18, 28, 38, 48, 57, 60, 61, 62, 63, 65, 68, 69, 71, 72, 74, 76, 77, 79, 80, 81, 82, 83, 84, 86, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=205) (rs:=[8, 18, 28, 38, 48, 57, 60, 61, 62, 63, 65, 68, 69, 71, 72, 74, 76, 77, 79, 80, 81, 82, 83, 84, 86, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 3641 (start 19) gridBound62 := runBound62

theorem grid : Lift.gate 206 13 19 frame split 28383
    (Carrier.stop 206 schedule gridBound62) = true := by decide +kernel

theorem entered : Lift.Entry rule 28383 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-20,32,40⟩ 103 19 28383
    (Carrier.stop 206 schedule gridBound62) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28383 ≤ 103 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 103 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 103 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28383 frame ∧
      Highway (fun i => orbit v (28383+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=103) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound62
