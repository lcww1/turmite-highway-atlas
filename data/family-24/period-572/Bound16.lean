import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound16 176 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e00000100200300400500600700000100200300400500600700800900a00b000000001002000001000000000001000001000000000000001002003004000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 18 "" 16384 5532
#last_grid gridBound16 runBound16

namespace Bound16
def rule := Lift.literal 175 [6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 54, 55, 57, 59, 60, 61, 63, 66, 67, 79, 87]
def split : Second.Split 6 := ⟨3,2,4,0,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(39,1),.east⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e00000100200300400500600700000100200300400500600700800900a00b000000001002000001000000000001000001000000000000001002003004000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 54, 55, 57, 59, 60, 61, 63, 66, 67, 79, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=175) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 54, 55, 57, 59, 60, 61, 63, 66, 67, 79, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 5532 (start 18) gridBound16 := runBound16

theorem grid : Lift.gate 176 35 18 frame split 41114
    (Carrier.stop 176 schedule gridBound16) = true := by decide +kernel

theorem entered : Lift.Entry rule 41114 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-14,-22,55,40⟩ 88 18 41114
    (Carrier.stop 176 schedule gridBound16) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41114 ≤ 88 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 88 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 88 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41114 frame ∧
      Highway (fun i => orbit v (41114+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=88) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound16
