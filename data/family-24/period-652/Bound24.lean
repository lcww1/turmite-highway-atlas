import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound24 196 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071000001002003004005006007008000001002000000000001000000001000000000000000000000000000001000001000001000000000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1935
#last_grid gridBound24 runBound24

namespace Bound24
def rule := Lift.literal 195 [7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 80, 89]
def split : Second.Split 7 := ⟨4,2,7,0,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071000001002003004005006007008000001002000000000001000000001000000000000000000000000000001000001000001000000000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 80, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=195) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 80, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 1935 (start 11) gridBound24 := runBound24

theorem grid : Lift.gate 196 14 11 frame split 13239
    (Carrier.stop 196 schedule gridBound24) = true := by decide +kernel

theorem entered : Lift.Entry rule 13239 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-19,26,27⟩ 98 11 13239
    (Carrier.stop 196 schedule gridBound24) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13239 ≤ 98 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 98 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 98 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13239 frame ∧
      Highway (fun i => orbit v (13239+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=98) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound24
