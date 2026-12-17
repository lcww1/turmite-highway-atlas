import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound26 152 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057000000001000001000000000001000000001002000001000001000001002000000001002003000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 19 "" 16384 2943
#last_grid gridBound26 runBound26

namespace Bound26
def rule := Lift.literal 151 [6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 63, 64, 65, 67, 69, 70]
def split : Second.Split 6 := ⟨0,3,5,3,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,20),.north⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057000000001000001000000000001000000001002000001000001000001002000000001002003000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 63, 64, 65, 67, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=151) (rs:=[6, 14, 22, 30, 38, 45, 49, 50, 53, 55, 57, 60, 61, 63, 64, 65, 67, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 2943 (start 19) gridBound26 := runBound26

theorem grid : Lift.gate 152 14 19 frame split 20729
    (Carrier.stop 152 schedule gridBound26) = true := by decide +kernel

theorem entered : Lift.Entry rule 20729 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-10,30,33⟩ 76 19 20729
    (Carrier.stop 152 schedule gridBound26) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20729 ≤ 76 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 76 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 76 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20729 frame ∧
      Highway (fun i => orbit v (20729+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=76) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound26
