import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound87 220 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607700000100200300400500600700800000100200300400500600700800000100200300400500600700000000100000000000100200300000100200300400000000000100000000100000100200300400500600700800900a00b00c00d00e00f010000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 19 "" 16384 3196
#last_grid gridBound87 runBound87

namespace Bound87
def rule := Lift.literal 219 [7, 16, 25, 34, 43, 60, 62, 63, 65, 66, 67, 72, 76, 77, 78, 80, 81, 89, 98, 107]
def split : Second.Split 7 := ⟨3,1,0,1,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,20),.west⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607700000100200300400500600700800000100200300400500600700800000100200300400500600700000000100000000000100200300000100200300400000000000100000000100000100200300400500600700800900a00b00c00d00e00f010000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[7, 16, 25, 34, 43, 60, 62, 63, 65, 66, 67, 72, 76, 77, 78, 80, 81, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=219) (rs:=[7, 16, 25, 34, 43, 60, 62, 63, 65, 66, 67, 72, 76, 77, 78, 80, 81, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 3196 (start 19) gridBound87 := runBound87

theorem grid : Lift.gate 220 16 19 frame split 29096
    (Carrier.stop 220 schedule gridBound87) = true := by decide +kernel

theorem entered : Lift.Entry rule 29096 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-11,33,36⟩ 110 19 29096
    (Carrier.stop 220 schedule gridBound87) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29096 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 110 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29096 frame ∧
      Highway (fun i => orbit v (29096+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound87
