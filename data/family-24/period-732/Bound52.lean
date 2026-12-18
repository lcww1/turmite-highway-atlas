import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound52 220 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807900000100200300400500600700800900000100200300400500600700800900a000000001002000001002000001000000000000000001000000000000001002003000000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 13 "" 16384 2262
#last_grid gridBound52 runBound52

namespace Bound52
def rule := Lift.literal 219 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 81, 84, 85, 96, 106]
def split : Second.Split 8 := ⟨5,1,1,0,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,10),.west⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807900000100200300400500600700800900000100200300400500600700800900a000000001002000001002000001000000000000000001000000000000001002003000000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 81, 84, 85, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=219) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 81, 84, 85, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 2262 (start 13) gridBound52 := runBound52

theorem grid : Lift.gate 220 15 13 frame split 16372
    (Carrier.stop 220 schedule gridBound52) = true := by decide +kernel

theorem entered : Lift.Entry rule 16372 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-9,-13,28,27⟩ 110 13 16372
    (Carrier.stop 220 schedule gridBound52) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16372 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 110 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16372 frame ∧
      Highway (fun i => orbit v (16372+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound52
