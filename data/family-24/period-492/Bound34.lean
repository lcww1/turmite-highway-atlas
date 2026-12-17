import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound34 194 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c000001002003004005006000001002003004005006000001002003004005006000001002003004005006007000000000001002003004000001000000000000000001000001000000000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 19 "" 16384 6616
#last_grid gridBound34 runBound34

namespace Bound34
def rule := Lift.literal 193 [5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 59, 60, 61, 69, 76, 83, 90]
def split : Second.Split 5 := ⟨1,2,1,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,28),.west⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c000001002003004005006000001002003004005006000001002003004005006000001002003004005006007000000000001002003004000001000000000000000001000001000000000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 59, 60, 61, 69, 76, 83, 90]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=193) (rs:=[5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 59, 60, 61, 69, 76, 83, 90]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 6616 (start 19) gridBound34 := runBound34

theorem grid : Lift.gate 194 15 19 frame split 33608
    (Carrier.stop 194 schedule gridBound34) = true := by decide +kernel

theorem entered : Lift.Entry rule 33608 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-15,33,47⟩ 97 19 33608
    (Carrier.stop 194 schedule gridBound34) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33608 ≤ 97 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 97 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 97 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33608 frame ∧
      Highway (fun i => orbit v (33608+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=97) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound34
