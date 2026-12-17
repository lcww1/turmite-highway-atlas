import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound13 162 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a000001002003004005000001002003004005000001002003004005000001002003004005000000000000001002000001002000000001002003000001002003004005006007008000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 26 "" 16384 4821
#last_grid gridBound13 runBound13

namespace Bound13
def rule := Lift.literal 161 [4, 10, 16, 22, 28, 37, 41, 42, 45, 48, 49, 50, 51, 57, 63, 69, 75]
def split : Second.Split 4 := ⟨0,2,3,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a000001002003004005000001002003004005000001002003004005000001002003004005000000000000001002000001002000000001002003000001002003004005006007008000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[4, 10, 16, 22, 28, 37, 41, 42, 45, 48, 49, 50, 51, 57, 63, 69, 75]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=161) (rs:=[4, 10, 16, 22, 28, 37, 41, 42, 45, 48, 49, 50, 51, 57, 63, 69, 75]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 4821 (start 26) gridBound13 := runBound13

theorem grid : Lift.gate 162 20 26 frame split 27500
    (Carrier.stop 162 schedule gridBound13) = true := by decide +kernel

theorem entered : Lift.Entry rule 27500 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-22,-14,42,42⟩ 81 26 27500
    (Carrier.stop 162 schedule gridBound13) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27500 ≤ 81 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 81 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 81 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27500 frame ∧
      Highway (fun i => orbit v (27500+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=81) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound13
