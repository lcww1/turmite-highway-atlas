import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound08 168 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f000001002003004005006000001002003004005006007008000000001002003000000000001002003000000000001002000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 1800
#last_grid gridBound08 runBound08

namespace Bound08
def rule := Lift.literal 167 [6, 14, 22, 30, 38, 46, 49, 50, 51, 55, 56, 57, 61, 62, 71, 78]
def split : Second.Split 6 := ⟨0,1,1,3,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-12),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f000001002003004005006000001002003004005006007008000000001002003000000000001002003000000000001002000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[6, 14, 22, 30, 38, 46, 49, 50, 51, 55, 56, 57, 61, 62, 71, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=167) (rs:=[6, 14, 22, 30, 38, 46, 49, 50, 51, 55, 56, 57, 61, 62, 71, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 1800 (start 20) gridBound08 := runBound08

theorem grid : Lift.gate 168 13 20 frame split 13545
    (Carrier.stop 168 schedule gridBound08) = true := by decide +kernel

theorem entered : Lift.Entry rule 13545 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-16,-13,25,29⟩ 84 20 13545
    (Carrier.stop 168 schedule gridBound08) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13545 ≤ 84 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 84 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 84 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13545 frame ∧
      Highway (fun i => orbit v (13545+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=84) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound08
