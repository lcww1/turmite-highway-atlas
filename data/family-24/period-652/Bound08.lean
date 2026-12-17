import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound08 164 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000000001000001002003000001000001000001002000001000001002003000001002003004000000000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1551
#last_grid gridBound08 runBound08

namespace Bound08
def rule := Lift.literal 163 [7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 61, 65, 67, 70, 72, 74, 78, 80, 81]
def split : Second.Split 7 := ⟨4,4,7,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000000001000001002003000001000001000001002000001000001002003000001002003004000000000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 61, 65, 67, 70, 72, 74, 78, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=163) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 61, 65, 67, 70, 72, 74, 78, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 1551 (start 11) gridBound08 := runBound08

theorem grid : Lift.gate 164 13 11 frame split 13163
    (Carrier.stop 164 schedule gridBound08) = true := by decide +kernel

theorem entered : Lift.Entry rule 13163 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-18,28,24⟩ 82 11 13163
    (Carrier.stop 164 schedule gridBound08) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13163 ≤ 82 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 82 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 82 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13163 frame ∧
      Highway (fun i => orbit v (13163+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=82) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound08
