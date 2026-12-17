import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound06 192 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000000000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004000000000001002003000001002000000001000001002003004000000000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 29 "" 16384 8728
#last_grid gridBound06 runBound06

namespace Bound06
def rule := Lift.literal 191 [4, 10, 16, 22, 28, 33, 35, 36, 37, 42, 44, 45, 48, 52, 53, 54, 59, 65, 71, 77, 83, 88, 90, 91, 92]
def split : Second.Split 4 := ⟨0,1,1,1,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,30),.west⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f04004104204304404504604704804904a04b04c04d04e04f05005105205305405505605705805905a05b05c05d05e05f060061062063064065066067000000000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004000000000001002003000001002000000001000001002003004000000000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[4, 10, 16, 22, 28, 33, 35, 36, 37, 42, 44, 45, 48, 52, 53, 54, 59, 65, 71, 77, 83, 88, 90, 91, 92]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=191) (rs:=[4, 10, 16, 22, 28, 33, 35, 36, 37, 42, 44, 45, 48, 52, 53, 54, 59, 65, 71, 77, 83, 88, 90, 91, 92]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 8728 (start 29) gridBound06 := runBound06

theorem grid : Lift.gate 192 15 29 frame split 42600
    (Carrier.stop 192 schedule gridBound06) = true := by decide +kernel

theorem entered : Lift.Entry rule 42600 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-25,-19,41,53⟩ 96 29 42600
    (Carrier.stop 192 schedule gridBound06) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42600 ≤ 96 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 96 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 96 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42600 frame ∧
      Highway (fun i => orbit v (42600+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=96) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound06
