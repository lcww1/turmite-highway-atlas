import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound04 150 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055000000001002003004000000001002003004005006007008000000000001000001002003004000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 3591
#last_grid gridBound04 runBound04

namespace Bound04
def rule := Lift.literal 149 [6, 14, 22, 30, 38, 45, 50, 52, 53, 54, 63, 64, 69, 70]
def split : Second.Split 6 := ⟨3,4,2,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-3),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055000000001002003004000000001002003004005006007008000000000001000001002003004000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[6, 14, 22, 30, 38, 45, 50, 52, 53, 54, 63, 64, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=149) (rs:=[6, 14, 22, 30, 38, 45, 50, 52, 53, 54, 63, 64, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 3591 (start 23) gridBound04 := runBound04

theorem grid : Lift.gate 150 17 23 frame split 28859
    (Carrier.stop 150 schedule gridBound04) = true := by decide +kernel

theorem entered : Lift.Entry rule 28859 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-8,41,35⟩ 75 23 28859
    (Carrier.stop 150 schedule gridBound04) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28859 ≤ 75 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 75 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 75 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28859 frame ∧
      Highway (fun i => orbit v (28859+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=75) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound04
