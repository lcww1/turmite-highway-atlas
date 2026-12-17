import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound07 172 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c000001002003004005000001002003004005000001002003004005000001002003004005000001002003004000000001002003000001002000001000001002003000000001000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 34 "" 16384 6480
#last_grid gridBound07 runBound07

namespace Bound07
def rule := Lift.literal 171 [4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 44, 46, 49, 53, 54, 59, 65, 71, 77, 83]
def split : Second.Split 4 := ⟨1,1,2,0,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-22),.south⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c000001002003004005000001002003004005000001002003004005000001002003004005000001002003004000000001002003000001002000001000001002003000000001000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 44, 46, 49, 53, 54, 59, 65, 71, 77, 83]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=171) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 44, 46, 49, 53, 54, 59, 65, 71, 77, 83]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 6480 (start 34) gridBound07 := runBound07

theorem grid : Lift.gate 172 14 34 frame split 31117
    (Carrier.stop 172 schedule gridBound07) = true := by decide +kernel

theorem entered : Lift.Entry rule 31117 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-30,-24,49,42⟩ 86 34 31117
    (Carrier.stop 172 schedule gridBound07) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31117 ≤ 86 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 86 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 86 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31117 frame ∧
      Highway (fun i => orbit v (31117+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=86) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound07
