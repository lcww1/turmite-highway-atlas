import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound10 120 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f040000001002003004005000000000001000000000001000001002000000001000001000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 26 "" 16384 4404
#last_grid gridBound10 runBound10

namespace Bound10
def rule := Lift.literal 119 [4, 10, 16, 22, 28, 33, 35, 37, 39, 41, 42, 45, 47, 48, 49, 51, 52, 53, 59]
def split : Second.Split 4 := ⟨1,0,4,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-14),.south⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f040000001002003004005000000000001000000000001000001002000000001000001000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 120 schedule :=
  Lift.checked (k:=119) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 39, 41, 42, 45, 47, 48, 49, 51, 52, 53, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=119) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 39, 41, 42, 45, 47, 48, 49, 51, 52, 53, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 120 schedule 4404 (start 26) gridBound10 := runBound10

theorem grid : Lift.gate 120 13 26 frame split 23713
    (Carrier.stop 120 schedule gridBound10) = true := by decide +kernel

theorem entered : Lift.Entry rule 23713 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-22,-15,44,40⟩ 60 26 23713
    (Carrier.stop 120 schedule gridBound10) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23713 ≤ 60 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 60 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 60 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23713 frame ∧
      Highway (fun i => orbit v (23713+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=60) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound10
