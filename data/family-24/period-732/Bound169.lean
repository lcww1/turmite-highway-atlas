import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound169 220 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076077078079000001002003004005006007008009000001002003004005006007008000000001002003004000001000001000001002000000001002000001000000001002003000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1647
#last_grid gridBound169 runBound169

namespace Bound169
def rule := Lift.literal 219 [8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 68, 70, 73, 74, 77, 79, 81, 86, 87, 96, 106]
def split : Second.Split 8 := ⟨2,4,7,3,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075076077078079000001002003004005006007008009000001002003004005006007008000000001002003004000001000001000001002000000001002000001000000001002003000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 68, 70, 73, 74, 77, 79, 81, 86, 87, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=219) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 68, 70, 73, 74, 77, 79, 81, 86, 87, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 1647 (start 11) gridBound169 := runBound169

theorem grid : Lift.gate 220 19 11 frame split 15976
    (Carrier.stop 220 schedule gridBound169) = true := by decide +kernel

theorem entered : Lift.Entry rule 15976 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-13,27,32⟩ 110 11 15976
    (Carrier.stop 220 schedule gridBound169) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15976 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 110 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15976 frame ∧
      Highway (fun i => orbit v (15976+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound169
