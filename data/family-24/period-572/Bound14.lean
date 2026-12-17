import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound14 150 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001000001002003004005006000001002000001002003004005000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 17 "" 16384 1323
#last_grid gridBound14 runBound14

namespace Bound14
def rule := Lift.literal 149 [6, 14, 22, 30, 38, 46, 48, 54, 57, 64, 66]
def split : Second.Split 6 := ⟨0,2,0,3,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001000001002003004005006000001002000001002003004005000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[6, 14, 22, 30, 38, 46, 48, 54, 57, 64, 66]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=149) (rs:=[6, 14, 22, 30, 38, 46, 48, 54, 57, 64, 66]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 1323 (start 17) gridBound14 := runBound14

theorem grid : Lift.gate 150 13 17 frame split 11595
    (Carrier.stop 150 schedule gridBound14) = true := by decide +kernel

theorem entered : Lift.Entry rule 11595 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-16,25,30⟩ 75 17 11595
    (Carrier.stop 150 schedule gridBound14) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 11595 ≤ 75 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 75 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 75 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 11595 frame ∧
      Highway (fun i => orbit v (11595+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=75) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound14
