import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound20 162 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001002003004005006007008009000000000000000000001002000001002000001002003004000001000001002003004000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 30 "" 16384 4529
#last_grid gridBound20 runBound20

namespace Bound20
def rule := Lift.literal 161 [6, 14, 22, 30, 38, 45, 50, 52, 57, 60, 63, 64, 65, 66, 67, 68, 78]
def split : Second.Split 6 := ⟨0,2,6,3,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,1),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001002003004005006007008009000000000000000000001002000001002000001002003004000001000001002003004000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[6, 14, 22, 30, 38, 45, 50, 52, 57, 60, 63, 64, 65, 66, 67, 68, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=161) (rs:=[6, 14, 22, 30, 38, 45, 50, 52, 57, 60, 63, 64, 65, 66, 67, 68, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 4529 (start 30) gridBound20 := runBound20

theorem grid : Lift.gate 162 21 30 frame split 33555
    (Carrier.stop 162 schedule gridBound20) = true := by decide +kernel

theorem entered : Lift.Entry rule 33555 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-26,-8,46,35⟩ 81 30 33555
    (Carrier.stop 162 schedule gridBound20) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33555 ≤ 81 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 81 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 81 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33555 frame ∧
      Highway (fun i => orbit v (33555+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=81) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound20
