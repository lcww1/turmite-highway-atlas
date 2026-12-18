import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound43 216 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008009000001002003004005006007008000001000001000000000001002003000001000001002003004005006000001000000001000001002003000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 12 "" 16384 3054
#last_grid gridBound43 runBound43

namespace Bound43
def rule := Lift.literal 215 [8, 18, 28, 38, 48, 57, 58, 59, 63, 65, 66, 68, 75, 77, 81, 82, 83, 85, 87, 96, 106]
def split : Second.Split 8 := ⟨0,4,7,5,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-7),.east⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008009000001002003004005006007008000001000001000000000001002003000001000001002003004005006000001000000001000001002003000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 63, 65, 66, 68, 75, 77, 81, 82, 83, 85, 87, 96, 106]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=215) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 63, 65, 66, 68, 75, 77, 81, 82, 83, 85, 87, 96, 106]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 3054 (start 12) gridBound43 := runBound43

theorem grid : Lift.gate 216 20 12 frame split 27838
    (Carrier.stop 216 schedule gridBound43) = true := by decide +kernel

theorem entered : Lift.Entry rule 27838 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-8,-15,34,37⟩ 108 12 27838
    (Carrier.stop 216 schedule gridBound43) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27838 ≤ 108 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 108 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 108 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27838 frame ∧
      Highway (fun i => orbit v (27838+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=108) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound43
