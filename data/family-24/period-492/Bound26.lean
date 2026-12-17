import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound26 162 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c000001002003004005006000001002003004005006000000001000001000000001000000000000000001000001002003000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 19 "" 16384 3229
#last_grid gridBound26 runBound26

namespace Bound26
def rule := Lift.literal 161 [5, 12, 19, 26, 33, 39, 42, 46, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60, 67, 74]
def split : Second.Split 5 := ⟨1,3,3,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-1),.west⟩
def schedule := 0x600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c000001002003004005006000001002003004005006000000001000001000000001000000000000000001000001002003000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[5, 12, 19, 26, 33, 39, 42, 46, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60, 67, 74]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=161) (rs:=[5, 12, 19, 26, 33, 39, 42, 46, 48, 49, 50, 51, 52, 54, 55, 57, 59, 60, 67, 74]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 3229 (start 19) gridBound26 := runBound26

theorem grid : Lift.gate 162 32 19 frame split 19434
    (Carrier.stop 162 schedule gridBound26) = true := by decide +kernel

theorem entered : Lift.Entry rule 19434 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-15,-16,32,36⟩ 81 19 19434
    (Carrier.stop 162 schedule gridBound26) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19434 ≤ 81 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 81 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 81 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19434 frame ∧
      Highway (fun i => orbit v (19434+i)) (Lift.period 5) (twice frame.unit) :=
  Completion.every (B:=81) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound26
