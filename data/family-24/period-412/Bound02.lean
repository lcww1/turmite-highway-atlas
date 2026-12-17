import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound02 164 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a000001002003004005000001002003004005000001002003004005000001002003004005006007000001002000001000001000000001000001000000001002000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 33 "" 16384 7015
#last_grid gridBound02 runBound02

namespace Bound02
def rule := Lift.literal 163 [4, 10, 16, 22, 28, 33, 34, 35, 38, 39, 41, 43, 44, 46, 48, 51, 59, 65, 71, 77]
def split : Second.Split 4 := ⟨0,0,2,1,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,-9),.south⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a000001002003004005000001002003004005000001002003004005000001002003004005006007000001002000001000001000000001000001000000001002000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 38, 39, 41, 43, 44, 46, 48, 51, 59, 65, 71, 77]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=163) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 38, 39, 41, 43, 44, 46, 48, 51, 59, 65, 71, 77]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 7015 (start 33) gridBound02 := runBound02

theorem grid : Lift.gate 164 21 33 frame split 33007
    (Carrier.stop 164 schedule gridBound02) = true := by decide +kernel

theorem entered : Lift.Entry rule 33007 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-29,-18,48,40⟩ 82 33 33007
    (Carrier.stop 164 schedule gridBound02) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33007 ≤ 82 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 82 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 82 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33007 frame ∧
      Highway (fun i => orbit v (33007+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=82) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound02
