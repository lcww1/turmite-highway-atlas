import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound19 218 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607700000100200300400500600700800900000100200300400500600700800900a000000000001002000001000000001000000001000001000000001000001002003000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 17 "" 16384 2507
#last_grid gridBound19 runBound19

namespace Bound19
def rule := Lift.literal 217 [8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 69, 70, 72, 74, 75, 77, 78, 80, 83, 84, 85, 96, 106]
def split : Second.Split 8 := ⟨5,4,7,0,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607700000100200300400500600700800900000100200300400500600700800900a000000000001002000001000000001000000001000001000000001000001002003000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 69, 70, 72, 74, 75, 77, 78, 80, 83, 84, 85, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=217) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 69, 70, 72, 74, 75, 77, 78, 80, 83, 84, 85, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 2507 (start 17) gridBound19 := runBound19

theorem grid : Lift.gate 218 17 17 frame split 23432
    (Carrier.stop 218 schedule gridBound19) = true := by decide +kernel

theorem entered : Lift.Entry rule 23432 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-13,36,29⟩ 109 17 23432
    (Carrier.stop 218 schedule gridBound19) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23432 ≤ 109 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 109 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 109 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23432 frame ∧
      Highway (fun i => orbit v (23432+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=109) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound19
