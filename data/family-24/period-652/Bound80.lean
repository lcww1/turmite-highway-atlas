import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound80 220 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607700000100200300400500600700800000100200300400500600700800000100200300400500600700800900a00b000000000001002003000000000001002003004000001000000000000001002000001000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 17 "" 16384 2404
#last_grid gridBound80 runBound80

namespace Bound80
def rule := Lift.literal 219 [7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 59, 60, 61, 62, 64, 69, 70, 71, 75, 76, 77, 89, 98, 107]
def split : Second.Split 7 := ⟨3,1,7,1,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,8),.west⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607700000100200300400500600700800000100200300400500600700800000100200300400500600700800900a00b000000000001002003000000000001002003004000001000000000000001002000001000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 59, 60, 61, 62, 64, 69, 70, 71, 75, 76, 77, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=219) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 59, 60, 61, 62, 64, 69, 70, 71, 75, 76, 77, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 2404 (start 17) gridBound80 := runBound80

theorem grid : Lift.gate 220 14 17 frame split 16308
    (Carrier.stop 220 schedule gridBound80) = true := by decide +kernel

theorem entered : Lift.Entry rule 16308 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-15,30,26⟩ 110 17 16308
    (Carrier.stop 220 schedule gridBound80) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16308 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 110 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16308 frame ∧
      Highway (fun i => orbit v (16308+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound80
