import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound65 192 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000001002003004005006007000001002003004005006007000001002003004005006000000000001002000000001000001000000000001000001000000000001000001000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 6442
#last_grid gridBound65 runBound65

namespace Bound65
def rule := Lift.literal 191 [6, 14, 22, 30, 38, 45, 47, 49, 51, 53, 54, 55, 57, 59, 60, 61, 63, 65, 66, 69, 70, 71, 78, 86, 94]
def split : Second.Split 6 := ⟨2,0,4,1,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000001002003004005006007000001002003004005006007000001002003004005006000000000001002000000001000001000000000001000001000000000001000001000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 51, 53, 54, 55, 57, 59, 60, 61, 63, 65, 66, 69, 70, 71, 78, 86, 94]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=191) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 51, 53, 54, 55, 57, 59, 60, 61, 63, 65, 66, 69, 70, 71, 78, 86, 94]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 6442 (start 23) gridBound65 := runBound65

theorem grid : Lift.gate 192 18 23 frame split 40081
    (Carrier.stop 192 schedule gridBound65) = true := by decide +kernel

theorem entered : Lift.Entry rule 40081 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-18,49,40⟩ 96 23 40081
    (Carrier.stop 192 schedule gridBound65) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40081 ≤ 96 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 96 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 96 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40081 frame ∧
      Highway (fun i => orbit v (40081+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=96) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound65
