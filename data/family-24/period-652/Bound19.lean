import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound19 220 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607700000100200300400500600700800000100200300400500600700800000100200300400500600700800000000100200300000100200300000100000000000100200000100200300000100000000100200000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 35 "" 16384 7017
#last_grid gridBound19 runBound19

namespace Bound19
def rule := Lift.literal 219 [7, 16, 25, 34, 43, 54, 57, 58, 60, 64, 67, 68, 69, 71, 75, 79, 80, 89, 98, 107]
def split : Second.Split 7 := ⟨4,3,4,0,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-28,-29),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607700000100200300400500600700800000100200300400500600700800000100200300400500600700800000000100200300000100200300000100000000000100200000100200300000100000000100200000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[7, 16, 25, 34, 43, 54, 57, 58, 60, 64, 67, 68, 69, 71, 75, 79, 80, 89, 98, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=219) (rs:=[7, 16, 25, 34, 43, 54, 57, 58, 60, 64, 67, 68, 69, 71, 75, 79, 80, 89, 98, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 7017 (start 35) gridBound19 := runBound19

theorem grid : Lift.gate 220 13 35 frame split 55395
    (Carrier.stop 220 schedule gridBound19) = true := by decide +kernel

theorem entered : Lift.Entry rule 55395 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-31,-30,50,55⟩ 110 35 55395
    (Carrier.stop 220 schedule gridBound19) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55395 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 110 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55395 frame ∧
      Highway (fun i => orbit v (55395+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound19
