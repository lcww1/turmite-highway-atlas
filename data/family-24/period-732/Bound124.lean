import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound124 200 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f00000100200300400500600700800900a00b00c00d00000100200300400500000000000000000100000000000000000000000100000100000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 29 "" 16384 2633
#last_grid gridBound124 runBound124

namespace Bound124
def rule := Lift.literal 199 [8, 18, 28, 38, 48, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 82, 96]
def split : Second.Split 8 := ⟨1,6,7,4,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,3),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f00000100200300400500600700800900a00b00c00d00000100200300400500000000000000000100000000000000000000000100000100000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[8, 18, 28, 38, 48, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 82, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=199) (rs:=[8, 18, 28, 38, 48, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 82, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 2633 (start 29) gridBound124 := runBound124

theorem grid : Lift.gate 200 29 29 frame split 25595
    (Carrier.stop 200 schedule gridBound124) = true := by decide +kernel

theorem entered : Lift.Entry rule 25595 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-25,-14,42,38⟩ 100 29 25595
    (Carrier.stop 200 schedule gridBound124) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25595 ≤ 100 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 100 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 100 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25595 frame ∧
      Highway (fun i => orbit v (25595+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=100) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound124
