import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound34 162 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058000001002003004005006000001000000001002000001000001002003004005000001002000000000000000001000001000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 21 "" 16384 2370
#last_grid gridBound34 runBound34

namespace Bound34
def rule := Lift.literal 161 [6, 14, 22, 30, 38, 45, 46, 47, 49, 51, 52, 53, 54, 55, 58, 64, 66, 69, 70, 72, 79]
def split : Second.Split 6 := ⟨0,4,6,3,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058000001002003004005006000001000000001002000001000001002003004005000001002000000000000000001000001000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 49, 51, 52, 53, 54, 55, 58, 64, 66, 69, 70, 72, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=161) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 49, 51, 52, 53, 54, 55, 58, 64, 66, 69, 70, 72, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 2370 (start 21) gridBound34 := runBound34

theorem grid : Lift.gate 162 22 21 frame split 15773
    (Carrier.stop 162 schedule gridBound34) = true := by decide +kernel

theorem entered : Lift.Entry rule 15773 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-16,32,31⟩ 81 21 15773
    (Carrier.stop 162 schedule gridBound34) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15773 ≤ 81 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 81 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 81 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15773 frame ∧
      Highway (fun i => orbit v (15773+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=81) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound34
