import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound64 206 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008000001000000001002000000000000000001000001000000000000001000000001000001002003004005000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 17 "" 16384 1943
#last_grid gridBound64 runBound64

namespace Bound64
def rule := Lift.literal 205 [8, 18, 28, 38, 48, 57, 58, 59, 65, 67, 68, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 84, 85, 87, 96]
def split : Second.Split 8 := ⟨4,6,7,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070071072073074075000001002003004005006007008000001000000001002000000000000000001000001000000000000001000000001000001002003004005000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 65, 67, 68, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 84, 85, 87, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=205) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 65, 67, 68, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 84, 85, 87, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 1943 (start 17) gridBound64 := runBound64

theorem grid : Lift.gate 206 21 17 frame split 18072
    (Carrier.stop 206 schedule gridBound64) = true := by decide +kernel

theorem entered : Lift.Entry rule 18072 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-13,-15,33,26⟩ 103 17 18072
    (Carrier.stop 206 schedule gridBound64) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18072 ≤ 103 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 103 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 103 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18072 frame ∧
      Highway (fun i => orbit v (18072+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=103) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound64
