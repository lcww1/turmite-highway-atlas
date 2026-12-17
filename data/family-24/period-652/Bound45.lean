import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound45 206 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072000001002003004005006007008000001002003004005006007000000000001000000001000001002003004000000000000000001002000000001002003004005000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 19 "" 16384 3889
#last_grid gridBound45 runBound45

namespace Bound45
def rule := Lift.literal 205 [7, 16, 25, 34, 43, 51, 52, 55, 61, 62, 65, 66, 67, 68, 69, 74, 76, 77, 79, 80, 81, 89, 98]
def split : Second.Split 7 := ⟨0,5,5,4,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072000001002003004005006007008000001002003004005006007000000000001000000001000001002003004000000000000000001002000000001002003004005000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 61, 62, 65, 66, 67, 68, 69, 74, 76, 77, 79, 80, 81, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=205) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 61, 62, 65, 66, 67, 68, 69, 74, 76, 77, 79, 80, 81, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 3889 (start 19) gridBound45 := runBound45

theorem grid : Lift.gate 206 13 19 frame split 28751
    (Carrier.stop 206 schedule gridBound45) = true := by decide +kernel

theorem entered : Lift.Entry rule 28751 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-18,33,38⟩ 103 19 28751
    (Carrier.stop 206 schedule gridBound45) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28751 ≤ 103 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 103 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 103 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28751 frame ∧
      Highway (fun i => orbit v (28751+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=103) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound45
