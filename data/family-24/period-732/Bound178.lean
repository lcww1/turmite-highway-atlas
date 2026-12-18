import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound178 210 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076077078079000001002003004005006007008000001002000001002000001002000001000001002000001000001000001002000000001000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 2169
#last_grid gridBound178 runBound178

namespace Bound178
def rule := Lift.literal 209 [8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 65, 66, 69, 71, 73, 76, 78, 81, 84, 87, 96]
def split : Second.Split 8 := ⟨2,5,7,3,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076077078079000001002003004005006007008000001002000001002000001002000001000001002000001000001000001002000000001000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 65, 66, 69, 71, 73, 76, 78, 81, 84, 87, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=209) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 65, 66, 69, 71, 73, 76, 78, 81, 84, 87, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 2169 (start 15) gridBound178 := runBound178

theorem grid : Lift.gate 210 21 15 frame split 18512
    (Carrier.stop 210 schedule gridBound178) = true := by decide +kernel

theorem entered : Lift.Entry rule 18512 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-15,31,29⟩ 105 15 18512
    (Carrier.stop 210 schedule gridBound178) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18512 ≤ 105 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 105 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 105 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18512 frame ∧
      Highway (fun i => orbit v (18512+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=105) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound178
