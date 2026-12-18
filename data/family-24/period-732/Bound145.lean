import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound145 198 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d000001002003004005006007008000001002003000000000000000000000001002000001002003000001002000000001000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1545
#last_grid gridBound145 runBound145

namespace Bound145
def rule := Lift.literal 197 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 66, 67, 70, 74, 77, 78, 79, 80, 81, 82, 83, 87, 96]
def split : Second.Split 8 := ⟨2,2,1,3,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-6),.east⟩
def schedule := 0x900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d000001002003004005006007008000001002003000000000000000000000001002000001002003000001002000000001000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 66, 67, 70, 74, 77, 78, 79, 80, 81, 82, 83, 87, 96]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=197) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 66, 67, 70, 74, 77, 78, 79, 80, 81, 82, 83, 87, 96]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 1545 (start 11) gridBound145 := runBound145

theorem grid : Lift.gate 198 21 11 frame split 15564
    (Carrier.stop 198 schedule gridBound145) = true := by decide +kernel

theorem entered : Lift.Entry rule 15564 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-7,-15,31,31⟩ 99 11 15564
    (Carrier.stop 198 schedule gridBound145) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15564 ≤ 99 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 99 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 99 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15564 frame ∧
      Highway (fun i => orbit v (15564+i)) (Lift.period 8) (twice frame.unit) :=
  Completion.every (B:=99) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound145
