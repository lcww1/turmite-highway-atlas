import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound172 208 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076077000001002003004005006007008009000000001000001002000001000000000001000001002000001000000001002000000000001000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 3015
#last_grid gridBound172 runBound172

namespace Bound172
def rule := Lift.literal 207 [8, 18, 28, 38, 48, 57, 58, 61, 63, 64, 65, 68, 69, 71, 74, 76, 77, 78, 80, 83, 85, 86, 96]
def split : Second.Split 8 := ⟨2,5,1,3,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,-27),.south⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076077000001002003004005006007008009000000001000001002000001000000000001000001002000001000000001002000000000001000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 63, 64, 65, 68, 69, 71, 74, 76, 77, 78, 80, 83, 85, 86, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=207) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 63, 64, 65, 68, 69, 71, 74, 76, 77, 78, 80, 83, 85, 86, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 3015 (start 11) gridBound172 := runBound172

theorem grid : Lift.gate 208 13 11 frame split 26555
    (Carrier.stop 208 schedule gridBound172) = true := by decide +kernel

theorem entered : Lift.Entry rule 26555 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-28,34,37⟩ 104 11 26555
    (Carrier.stop 208 schedule gridBound172) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26555 ≤ 104 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 104 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 104 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26555 frame ∧
      Highway (fun i => orbit v (26555+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=104) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound172
