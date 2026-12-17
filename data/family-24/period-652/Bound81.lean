import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound81 194 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f000001002003004005006007000001000001000001000000000000000001000000000001000000000000000001000001002000000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 13 "" 16384 3090
#last_grid gridBound81 runBound81

namespace Bound81
def rule := Lift.literal 193 [7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 81, 89]
def split : Second.Split 7 := ⟨1,4,1,3,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f000001002003004005006007000001000001000001000000000000000001000000000001000000000000000001000001002000000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 81, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=193) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 81, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 3090 (start 13) gridBound81 := runBound81

theorem grid : Lift.gate 194 20 13 frame split 20070
    (Carrier.stop 194 schedule gridBound81) = true := by decide +kernel

theorem entered : Lift.Entry rule 20070 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-9,-15,31,27⟩ 97 13 20070
    (Carrier.stop 194 schedule gridBound81) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20070 ≤ 97 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 97 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 97 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20070 frame ∧
      Highway (fun i => orbit v (20070+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=97) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound81
