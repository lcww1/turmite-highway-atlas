import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound05 152 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050000001002003004005000001002003004005000001002003004005000001002003004000001002003004000000000000000001000000000000001002000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 23 "" 16384 4565
#last_grid gridBound05 runBound05

namespace Bound05
def rule := Lift.literal 151 [4, 10, 16, 22, 28, 33, 35, 38, 39, 40, 41, 43, 44, 45, 46, 47, 52, 57, 63, 69, 75]
def split : Second.Split 4 := ⟨0,1,0,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,8),.east⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050000001002003004005000001002003004005000001002003004005000001002003004000001002003004000000000000000001000000000000001002000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[4, 10, 16, 22, 28, 33, 35, 38, 39, 40, 41, 43, 44, 45, 46, 47, 52, 57, 63, 69, 75]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=151) (rs:=[4, 10, 16, 22, 28, 33, 35, 38, 39, 40, 41, 43, 44, 45, 46, 47, 52, 57, 63, 69, 75]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 4565 (start 23) gridBound05 := runBound05

theorem grid : Lift.gate 152 33 23 frame split 23424
    (Carrier.stop 152 schedule gridBound05) = true := by decide +kernel

theorem entered : Lift.Entry rule 23424 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-13,42,38⟩ 76 23 23424
    (Carrier.stop 152 schedule gridBound05) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23424 ≤ 76 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 76 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 76 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23424 frame ∧
      Highway (fun i => orbit v (23424+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=76) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound05
