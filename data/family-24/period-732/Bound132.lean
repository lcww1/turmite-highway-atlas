import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound132 228 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b07c07d07e07f08008100000100200300400500600700800900000100200300400500600700800900000100000100200300400500000000100200300400500600700800900a00b000001000000001000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 4200
#last_grid gridBound132 runBound132

namespace Bound132
def rule := Lift.literal 227 [8, 18, 28, 38, 48, 57, 58, 60, 62, 63, 65, 77, 78, 84, 86, 96, 106]
def split : Second.Split 8 := ⟨2,0,6,3,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f07007107207307407507607707807907a07b07c07d07e07f08008100000100200300400500600700800900000100200300400500600700800900000100000100200300400500000000100200300400500600700800900a00b000001000000001000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 62, 63, 65, 77, 78, 84, 86, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=227) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 62, 63, 65, 77, 78, 84, 86, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 4200 (start 18) gridBound132 := runBound132

theorem grid : Lift.gate 228 18 18 frame split 35321
    (Carrier.stop 228 schedule gridBound132) = true := by decide +kernel

theorem entered : Lift.Entry rule 35321 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-14,-18,38,36⟩ 114 18 35321
    (Carrier.stop 228 schedule gridBound132) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35321 ≤ 114 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 114 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 114 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35321 frame ∧
      Highway (fun i => orbit v (35321+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=114) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound132
