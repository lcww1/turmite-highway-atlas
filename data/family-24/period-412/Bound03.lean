import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound03 216 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070000000000001000001002003000001000001002000000001002000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005006000000000001000001002003000001000001002000000001002000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 32 "" 16384 12977
#last_grid gridBound03 runBound03

namespace Bound03
def rule := Lift.literal 215 [4, 10, 16, 22, 28, 35, 38, 39, 42, 44, 48, 50, 51, 52, 59, 65, 71, 77, 83, 90, 93, 94, 97, 99, 103, 105, 106, 107]
def split : Second.Split 4 := ⟨1,2,1,0,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-29),.south⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d06e06f070000000000001000001002003000001000001002000000001002000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005006000000000001000001002003000001000001002000000001002000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[4, 10, 16, 22, 28, 35, 38, 39, 42, 44, 48, 50, 51, 52, 59, 65, 71, 77, 83, 90, 93, 94, 97, 99, 103, 105, 106, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=215) (rs:=[4, 10, 16, 22, 28, 35, 38, 39, 42, 44, 48, 50, 51, 52, 59, 65, 71, 77, 83, 90, 93, 94, 97, 99, 103, 105, 106, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 12977 (start 32) gridBound03 := runBound03

theorem grid : Lift.gate 216 17 32 frame split 66743
    (Carrier.stop 216 schedule gridBound03) = true := by decide +kernel

theorem entered : Lift.Entry rule 66743 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-28,-34,58,62⟩ 108 32 66743
    (Carrier.stop 216 schedule gridBound03) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66743 ≤ 108 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 108 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 108 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66743 frame ∧
      Highway (fun i => orbit v (66743+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=108) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound03
