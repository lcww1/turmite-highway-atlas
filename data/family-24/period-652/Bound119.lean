import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound119 196 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071000001002003004005006007008000001000001002000000001000001000000001000000001002003004005000000000001002000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 17 "" 16384 1946
#last_grid gridBound119 runBound119

namespace Bound119
def rule := Lift.literal 195 [7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 66, 67, 69, 70, 72, 74, 75, 78, 80, 89]
def split : Second.Split 7 := ⟨2,2,7,2,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071000001002003004005006007008000001000001002000000001000001000000001000000001002003004005000000000001002000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 66, 67, 69, 70, 72, 74, 75, 78, 80, 89]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=195) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 66, 67, 69, 70, 72, 74, 75, 78, 80, 89]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 1946 (start 17) gridBound119 := runBound119

theorem grid : Lift.gate 196 15 17 frame split 15241
    (Carrier.stop 196 schedule gridBound119) = true := by decide +kernel

theorem entered : Lift.Entry rule 15241 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-15,25,30⟩ 98 17 15241
    (Carrier.stop 196 schedule gridBound119) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15241 ≤ 98 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 98 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 98 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15241 frame ∧
      Highway (fun i => orbit v (15241+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=98) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound119
