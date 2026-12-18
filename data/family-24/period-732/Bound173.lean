import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound173 190 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007100000100000100200000000100200300000000100200000000000000000000000000100000100200300400500600700800900a00b00c000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 21 "" 16384 2062
#last_grid gridBound173 runBound173

namespace Bound173
def rule := Lift.literal 189 [8, 18, 28, 38, 48, 61, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 78, 79, 82, 84]
def split : Second.Split 8 := ⟨2,5,2,3,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,19),.north⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007100000100000100200000000100200300000000100200000000000000000000000000100000100200300400500600700800900a00b00c000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[8, 18, 28, 38, 48, 61, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 78, 79, 82, 84]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=189) (rs:=[8, 18, 28, 38, 48, 61, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 78, 79, 82, 84]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 2062 (start 21) gridBound173 := runBound173

theorem grid : Lift.gate 190 13 21 frame split 19547
    (Carrier.stop 190 schedule gridBound173) = true := by decide +kernel

theorem entered : Lift.Entry rule 19547 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-17,-10,29,31⟩ 95 21 19547
    (Carrier.stop 190 schedule gridBound173) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19547 ≤ 95 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 95 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 95 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19547 frame ∧
      Highway (fun i => orbit v (19547+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=95) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound173
