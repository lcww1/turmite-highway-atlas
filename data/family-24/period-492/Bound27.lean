import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound27 212 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000000000000000000000000001002000000001002000000001002003004000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 26 "" 16384 6036
#last_grid gridBound27 runBound27

namespace Bound27
def rule := Lift.literal 211 [5, 12, 19, 26, 33, 39, 40, 45, 46, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 67, 74, 81, 88, 95, 101, 102]
def split : Second.Split 5 := ⟨1,0,3,1,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-2),.south⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000000000000000000000000001002000000001002000000001002003004000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[5, 12, 19, 26, 33, 39, 40, 45, 46, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 67, 74, 81, 88, 95, 101, 102]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=211) (rs:=[5, 12, 19, 26, 33, 39, 40, 45, 46, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60, 67, 74, 81, 88, 95, 101, 102]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 6036 (start 26) gridBound27 := runBound27

theorem grid : Lift.gate 212 26 26 frame split 33313
    (Carrier.stop 212 schedule gridBound27) = true := by decide +kernel

theorem entered : Lift.Entry rule 33313 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-22,-16,39,39⟩ 106 26 33313
    (Carrier.stop 212 schedule gridBound27) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33313 ≤ 106 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 106 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 106 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33313 frame ∧
      Highway (fun i => orbit v (33313+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=106) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound27
