import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound14 154 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056000001002003004005000001002003004005000001002003004000001000001000001000001002003000000001000000001002003004000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 22 "" 16384 4875
#last_grid gridBound14 runBound14

namespace Bound14
def rule := Lift.literal 153 [4, 10, 16, 22, 28, 35, 40, 41, 43, 44, 48, 50, 52, 54, 59, 65, 71]
def split : Second.Split 4 := ⟨1,0,0,0,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,-8),.east⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f050051052053054055056000001002003004005000001002003004005000001002003004000001000001000001000001002003000000001000000001002003004000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[4, 10, 16, 22, 28, 35, 40, 41, 43, 44, 48, 50, 52, 54, 59, 65, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=153) (rs:=[4, 10, 16, 22, 28, 35, 40, 41, 43, 44, 48, 50, 52, 54, 59, 65, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 4875 (start 22) gridBound14 := runBound14

theorem grid : Lift.gate 154 16 22 frame split 26828
    (Carrier.stop 154 schedule gridBound14) = true := by decide +kernel

theorem entered : Lift.Entry rule 26828 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-18,-12,33,43⟩ 77 22 26828
    (Carrier.stop 154 schedule gridBound14) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26828 ≤ 77 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 77 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 77 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26828 frame ∧
      Highway (fun i => orbit v (26828+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=77) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound14
