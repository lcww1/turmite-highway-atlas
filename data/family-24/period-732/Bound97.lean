import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound97 222 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b00000100200300400500600700800900000100200300400500600700800900a00000100200000000000000000100200300400500000100000100000100000100000000100200300000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 23 "" 16384 3395
#last_grid gridBound97 runBound97

namespace Bound97
def rule := Lift.literal 221 [8, 18, 28, 38, 48, 59, 63, 64, 66, 68, 70, 72, 78, 79, 80, 81, 82, 85, 96, 106]
def split : Second.Split 8 := ⟨1,3,7,4,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,18),.north⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b00000100200300400500600700800900000100200300400500600700800900a00000100200000000000000000100200300400500000100000100000100000100000000100200300000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[8, 18, 28, 38, 48, 59, 63, 64, 66, 68, 70, 72, 78, 79, 80, 81, 82, 85, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=221) (rs:=[8, 18, 28, 38, 48, 59, 63, 64, 66, 68, 70, 72, 78, 79, 80, 81, 82, 85, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 3395 (start 23) gridBound97 := runBound97

theorem grid : Lift.gate 222 13 23 frame split 31345
    (Carrier.stop 222 schedule gridBound97) = true := by decide +kernel

theorem entered : Lift.Entry rule 31345 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-19,-14,37,34⟩ 111 23 31345
    (Carrier.stop 222 schedule gridBound97) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31345 ≤ 111 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 111 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 111 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31345 frame ∧
      Highway (fun i => orbit v (31345+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=111) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound97
