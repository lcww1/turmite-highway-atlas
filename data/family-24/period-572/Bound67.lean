import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound67 162 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001002003004005006007008009000001002003000001002003000001002003004000000001002000000001002000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 3419
#last_grid gridBound67 runBound67

namespace Bound67
def rule := Lift.literal 161 [6, 14, 22, 30, 38, 46, 47, 50, 51, 54, 55, 60, 64, 68, 78]
def split : Second.Split 6 := ⟨1,4,4,2,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-24),.east⟩
def schedule := 0x700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056057058059000001002003004005006007008009000001002003000001002003000001002003004000000001002000000001002000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[6, 14, 22, 30, 38, 46, 47, 50, 51, 54, 55, 60, 64, 68, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=161) (rs:=[6, 14, 22, 30, 38, 46, 47, 50, 51, 54, 55, 60, 64, 68, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 3419 (start 20) gridBound67 := runBound67

theorem grid : Lift.gate 162 15 20 frame split 27268
    (Carrier.stop 162 schedule gridBound67) = true := by decide +kernel

theorem entered : Lift.Entry rule 27268 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-16,-27,38,41⟩ 81 20 27268
    (Carrier.stop 162 schedule gridBound67) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27268 ≤ 81 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 81 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 81 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27268 frame ∧
      Highway (fun i => orbit v (27268+i)) (Lift.period 6) (twice frame.unit) :=
  Completion.every (B:=81) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound67
