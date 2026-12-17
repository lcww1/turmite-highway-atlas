import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound112 160 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001002000000001000001000001000000001002003004005000000000001002000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 17 "" 16384 1640
#last_grid gridBound112 runBound112

namespace Bound112
def rule := Lift.literal 159 [7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 66, 67, 69, 71, 73, 74, 77]
def split : Second.Split 7 := ⟨2,3,7,2,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001002000000001000001000001000000001002003004005000000000001002000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 66, 67, 69, 71, 73, 74, 77]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=159) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 66, 67, 69, 71, 73, 74, 77]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 1640 (start 17) gridBound112 := runBound112

theorem grid : Lift.gate 160 15 17 frame split 13425
    (Carrier.stop 160 schedule gridBound112) = true := by decide +kernel

theorem entered : Lift.Entry rule 13425 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-15,25,26⟩ 80 17 13425
    (Carrier.stop 160 schedule gridBound112) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13425 ≤ 80 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 80 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 80 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13425 frame ∧
      Highway (fun i => orbit v (13425+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=80) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound112
