import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound47 162 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001002003004005006007000001002000000000001002003004000001002003004005006007008000000001000000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 3846
#last_grid gridBound47 runBound47

namespace Bound47
def rule := Lift.literal 161 [6, 14, 22, 30, 38, 47, 48, 50, 51, 60, 65, 66, 67, 70, 78]
def split : Second.Split 6 := ⟨1,1,5,2,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(4,34),.west⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001002003004005006007000001002000000000001002003004000001002003004005006007008000000001000000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[6, 14, 22, 30, 38, 47, 48, 50, 51, 60, 65, 66, 67, 70, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=161) (rs:=[6, 14, 22, 30, 38, 47, 48, 50, 51, 60, 65, 66, 67, 70, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 3846 (start 23) gridBound47 := runBound47

theorem grid : Lift.gate 162 15 23 frame split 30416
    (Carrier.stop 162 schedule gridBound47) = true := by decide +kernel

theorem entered : Lift.Entry rule 30416 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-10,39,48⟩ 81 23 30416
    (Carrier.stop 162 schedule gridBound47) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30416 ≤ 81 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 81 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 81 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30416 frame ∧
      Highway (fun i => orbit v (30416+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=81) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound47
