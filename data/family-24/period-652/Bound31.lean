import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound31 178 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d000001002000001002000000001002000001002003000000000000001002003000000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 15 "" 16384 3109
#last_grid gridBound31 runBound31

namespace Bound31
def rule := Lift.literal 177 [7, 16, 25, 34, 43, 51, 53, 54, 58, 59, 60, 61, 65, 68, 69, 72, 75]
def split : Second.Split 7 := ⟨4,2,0,0,3,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f06006106206306406506606706806906a06b06c06d000001002000001002000000001002000001002003000000000000001002003000000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[7, 16, 25, 34, 43, 51, 53, 54, 58, 59, 60, 61, 65, 68, 69, 72, 75]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=177) (rs:=[7, 16, 25, 34, 43, 51, 53, 54, 58, 59, 60, 61, 65, 68, 69, 72, 75]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 3109 (start 15) gridBound31 := runBound31

theorem grid : Lift.gate 178 13 15 frame split 22983
    (Carrier.stop 178 schedule gridBound31) = true := by decide +kernel

theorem entered : Lift.Entry rule 22983 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-11,-12,32,31⟩ 89 15 22983
    (Carrier.stop 178 schedule gridBound31) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22983 ≤ 89 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 89 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 89 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22983 frame ∧
      Highway (fun i => orbit v (22983+i)) (Lift.period 7) (twice frame.unit) :=
  Completion.every (B:=89) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound31
