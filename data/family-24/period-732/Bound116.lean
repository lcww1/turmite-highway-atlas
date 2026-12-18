import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound116 168 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c000001002003000001000001002003000001002003004005000001000001000001002003004005000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 1879
#last_grid gridBound116 runBound116

namespace Bound116
def rule := Lift.literal 167 [8, 18, 28, 38, 48, 57, 63, 65, 67, 73, 77, 79, 83]
def split : Second.Split 8 := ⟨1,5,8,4,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c000001002003000001000001002003000001002003004005000001000001000001002003004005000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[8, 18, 28, 38, 48, 57, 63, 65, 67, 73, 77, 79, 83]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=167) (rs:=[8, 18, 28, 38, 48, 57, 63, 65, 67, 73, 77, 79, 83]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 1879 (start 15) gridBound116 := runBound116

theorem grid : Lift.gate 168 13 15 frame split 19403
    (Carrier.stop 168 schedule gridBound116) = true := by decide +kernel

theorem entered : Lift.Entry rule 19403 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-18,25,35⟩ 84 15 19403
    (Carrier.stop 168 schedule gridBound116) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19403 ≤ 84 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 84 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 84 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19403 frame ∧
      Highway (fun i => orbit v (19403+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=84) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound116
