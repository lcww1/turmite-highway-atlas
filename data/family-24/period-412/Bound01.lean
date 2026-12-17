import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound01 178 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000000000001000000001002003000001002003000001002000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 24 "" 16384 8672
#last_grid gridBound01 runBound01

namespace Bound01
def rule := Lift.literal 177 [4, 10, 16, 22, 28, 35, 36, 37, 40, 44, 48, 49, 51, 52, 53, 59, 65, 71, 77, 83]
def split : Second.Split 4 := ⟨1,2,3,0,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-11),.east⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000000000001000000001002003000001002003000001002000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 40, 44, 48, 49, 51, 52, 53, 59, 65, 71, 77, 83]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=177) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 40, 44, 48, 49, 51, 52, 53, 59, 65, 71, 77, 83]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 8672 (start 24) gridBound01 := runBound01

theorem grid : Lift.gate 178 20 24 frame split 44242
    (Carrier.stop 178 schedule gridBound01) = true := by decide +kernel

theorem entered : Lift.Entry rule 44242 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-20,-19,47,56⟩ 89 24 44242
    (Carrier.stop 178 schedule gridBound01) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44242 ≤ 89 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 89 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 89 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44242 frame ∧
      Highway (fun i => orbit v (44242+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=89) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound01
