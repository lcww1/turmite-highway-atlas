import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound16 134 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c000000001002003000000000001000001000000001002003004005000000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 22 "" 16384 2816
#last_grid gridBound16 runBound16

namespace Bound16
def rule := Lift.literal 133 [5, 12, 19, 26, 33, 39, 42, 43, 44, 50, 51, 53, 55, 56, 57, 61, 62]
def split : Second.Split 5 := ⟨0,2,4,2,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,17),.north⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c000000001002003000000000001000001000000001002003004005000000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 44, 50, 51, 53, 55, 56, 57, 61, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=133) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 44, 50, 51, 53, 55, 56, 57, 61, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 2816 (start 22) gridBound16 := runBound16

theorem grid : Lift.gate 134 14 22 frame split 17815
    (Carrier.stop 134 schedule gridBound16) = true := by decide +kernel

theorem entered : Lift.Entry rule 17815 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-14,36,34⟩ 67 22 17815
    (Carrier.stop 134 schedule gridBound16) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17815 ≤ 67 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 67 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 67 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17815 frame ∧
      Highway (fun i => orbit v (17815+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=67) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound16
