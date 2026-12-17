import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound04 134 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c000000001002003000001002000000001002000000000001002000000001002003000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 16 "" 16384 1232
#last_grid gridBound04 runBound04

namespace Bound04
def rule := Lift.literal 133 [5, 12, 19, 26, 33, 40, 44, 45, 48, 49, 50, 53, 54, 57, 61, 62]
def split : Second.Split 5 := ⟨0,0,4,2,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-11),.east⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c000000001002003000001002000000001002000000000001002000000001002003000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[5, 12, 19, 26, 33, 40, 44, 45, 48, 49, 50, 53, 54, 57, 61, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=133) (rs:=[5, 12, 19, 26, 33, 40, 44, 45, 48, 49, 50, 53, 54, 57, 61, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 1232 (start 16) gridBound04 := runBound04

theorem grid : Lift.gate 134 15 16 frame split 8830
    (Carrier.stop 134 schedule gridBound04) = true := by decide +kernel

theorem entered : Lift.Entry rule 8830 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-12,-14,23,26⟩ 67 16 8830
    (Carrier.stop 134 schedule gridBound04) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 8830 ≤ 67 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 67 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 67 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 8830 frame ∧
      Highway (fun i => orbit v (8830+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=67) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound04
