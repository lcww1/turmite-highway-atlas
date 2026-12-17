import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound01 210 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076000001002003004005006007008000001002003004005006007008009000000001002003004005000000000001002000001002003004005000000001000000001000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1879
#last_grid gridBound01 runBound01

namespace Bound01
def rule := Lift.literal 209 [7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 57, 58, 60, 61, 67, 70, 71, 72, 78, 79, 89, 98]
def split : Second.Split 7 := ⟨4,5,6,0,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076000001002003004005006007008000001002003004005006007008009000000001002003004005000000000001002000001002003004005000000001000000001000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 57, 58, 60, 61, 67, 70, 71, 72, 78, 79, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=209) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 57, 58, 60, 61, 67, 70, 71, 72, 78, 79, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 1879 (start 11) gridBound01 := runBound01

theorem grid : Lift.gate 210 19 11 frame split 14428
    (Carrier.stop 210 schedule gridBound01) = true := by decide +kernel

theorem entered : Lift.Entry rule 14428 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-13,27,25⟩ 105 11 14428
    (Carrier.stop 210 schedule gridBound01) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14428 ≤ 105 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 105 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 105 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14428 frame ∧
      Highway (fun i => orbit v (14428+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=105) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound01
