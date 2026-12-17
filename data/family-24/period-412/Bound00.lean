import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runBound00 128 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f040041042043044000001002003004005000001002003004005000000000001000000001002003004005000000001002003000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 24 "" 16384 5245
#last_grid gridBound00 runBound00

namespace Bound00
def rule := Lift.literal 127 [4, 10, 16, 22, 28, 33, 34, 35, 39, 40, 46, 47, 49, 50, 51, 57, 63]
def split : Second.Split 4 := ⟨1,2,4,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-13),.south⟩
def schedule := 0x500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e03f040041042043044000001002003004005000001002003004005000000000001000000001002003004005000000001002003000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 128 schedule :=
  Lift.checked (k:=127) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 39, 40, 46, 47, 49, 50, 51, 57, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=127) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 39, 40, 46, 47, 49, 50, 51, 57, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 128 schedule 5245 (start 24) gridBound00 := runBound00

theorem grid : Lift.gate 128 16 24 frame split 28127
    (Carrier.stop 128 schedule gridBound00) = true := by decide +kernel

theorem entered : Lift.Entry rule 28127 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-20,-17,41,42⟩ 64 24 28127
    (Carrier.stop 128 schedule gridBound00) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28127 ≤ 64 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 64 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 64 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28127 frame ∧
      Highway (fun i => orbit v (28127+i)) (Lift.period 4) (twice frame.unit) :=
  Completion.every (B:=64) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Bound00
