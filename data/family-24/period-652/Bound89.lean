import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound89 212 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707800000100200300400500600700800000100200300400500600700000000100000100200300400000000000100000000100200000100000000100200300000000000000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 26 "" 16384 4413
#last_grid gridBound89 runBound89

namespace Bound89
def rule := Lift.literal 211 [7, 16, 25, 34, 43, 55, 56, 57, 58, 62, 63, 65, 68, 69, 71, 72, 73, 78, 80, 81, 89, 98]
def split : Second.Split 7 := ⟨3,0,6,1,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-7),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707800000100200300400500600700800000100200300400500600700000000100000100200300400000000000100000000100200000100000000100200300000000000000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[7, 16, 25, 34, 43, 55, 56, 57, 58, 62, 63, 65, 68, 69, 71, 72, 73, 78, 80, 81, 89, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=211) (rs:=[7, 16, 25, 34, 43, 55, 56, 57, 58, 62, 63, 65, 68, 69, 71, 72, 73, 78, 80, 81, 89, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 4413 (start 26) gridBound89 := runBound89

theorem grid : Lift.gate 212 15 26 frame split 35199
    (Carrier.stop 212 schedule gridBound89) = true := by decide +kernel

theorem entered : Lift.Entry rule 35199 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-22,-10,38,39⟩ 106 26 35199
    (Carrier.stop 212 schedule gridBound89) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35199 ≤ 106 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 106 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 106 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35199 frame ∧
      Highway (fun i => orbit v (35199+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=106) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound89
