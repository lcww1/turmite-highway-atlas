import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound181 196 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b000001002003004005006007008000000000000001000001000001002000001000000001000001000000000000001000000001002003004000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 19 "" 16384 2875
#last_grid gridBound181 runBound181

namespace Bound181
def rule := Lift.literal 195 [8, 18, 28, 38, 48, 58, 59, 64, 65, 67, 68, 69, 70, 72, 74, 75, 77, 80, 82, 84, 85, 86, 87, 96]
def split : Second.Split 8 := ⟨2,6,1,3,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,16),.north⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b000001002003004005006007008000000000000001000001000001002000001000000001000001000000000000001000000001002003004000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[8, 18, 28, 38, 48, 58, 59, 64, 65, 67, 68, 69, 70, 72, 74, 75, 77, 80, 82, 84, 85, 86, 87, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=195) (rs:=[8, 18, 28, 38, 48, 58, 59, 64, 65, 67, 68, 69, 70, 72, 74, 75, 77, 80, 82, 84, 85, 86, 87, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 2875 (start 19) gridBound181 := runBound181

theorem grid : Lift.gate 196 16 19 frame split 25733
    (Carrier.stop 196 schedule gridBound181) = true := by decide +kernel

theorem entered : Lift.Entry rule 25733 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-12,33,33⟩ 98 19 25733
    (Carrier.stop 196 schedule gridBound181) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25733 ≤ 98 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 98 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 98 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25733 frame ∧
      Highway (fun i => orbit v (25733+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=98) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound181
