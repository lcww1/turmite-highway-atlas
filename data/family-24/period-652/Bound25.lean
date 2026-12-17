import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound25 214 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a000001002003004005006007008000001002003004005006007008009000000001000000001002003000000000000000000000001000000000001002000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1438
#last_grid gridBound25 runBound25

namespace Bound25
def rule := Lift.literal 213 [7, 16, 25, 34, 43, 51, 52, 53, 58, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 75, 76, 78, 79, 89, 98]
def split : Second.Split 7 := ⟨0,3,1,4,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a000001002003004005006007008000001002003004005006007008009000000001000000001002003000000000000000000000001000000000001002000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 75, 76, 78, 79, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=213) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 75, 76, 78, 79, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 1438 (start 11) gridBound25 := runBound25

theorem grid : Lift.gate 214 16 11 frame split 12878
    (Carrier.stop 214 schedule gridBound25) = true := by decide +kernel

theorem entered : Lift.Entry rule 12878 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-13,30,27⟩ 107 11 12878
    (Carrier.stop 214 schedule gridBound25) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12878 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 107 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12878 frame ∧
      Highway (fun i => orbit v (12878+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound25
