import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound12 128 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f040041042043044045046047048000001002003004000000001002000001000001000001002000001002003000001002000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 25 "" 16384 2761
#last_grid gridBound12 runBound12

namespace Bound12
def rule := Lift.literal 127 [4, 10, 16, 22, 28, 35, 36, 39, 43, 46, 48, 50, 53, 54, 59]
def split : Second.Split 4 := ⟨0,2,2,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-9),.south⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f040041042043044045046047048000001002003004000000001002000001000001000001002000001002003000001002000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 128 schedule :=
  Lift.checked (k:=127) (rs:=[4, 10, 16, 22, 28, 35, 36, 39, 43, 46, 48, 50, 53, 54, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=127) (rs:=[4, 10, 16, 22, 28, 35, 36, 39, 43, 46, 48, 50, 53, 54, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 128 schedule 2761 (start 25) gridBound12 := runBound12

theorem grid : Lift.gate 128 17 25 frame split 16095
    (Carrier.stop 128 schedule gridBound12) = true := by decide +kernel

theorem entered : Lift.Entry rule 16095 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-21,-14,37,37⟩ 64 25 16095
    (Carrier.stop 128 schedule gridBound12) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16095 ≤ 64 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 64 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 64 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16095 frame ∧
      Highway (fun i => orbit v (16095+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=64) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound12
