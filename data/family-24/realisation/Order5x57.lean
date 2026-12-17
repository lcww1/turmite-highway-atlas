import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder5x57 114 0x400500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e000001002003004000001002003004005006000000000001002003004000001000000001002000001002003004005000001002003004000001002003004000001002003004000001002003004000001002003 20 "" 16384 2577
#last_grid gridOrder5x57 runOrder5x57

namespace Order5x57
def rule := Lift.literal 113 [3, 8, 13, 18, 23, 29, 32, 33, 35, 40, 41, 42, 49, 54]
def split : Second.Split 3 := ⟨0,1,3,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-21),.south⟩
def schedule := 0x400500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e000001002003004000001002003004005006000000000001002003004000001000000001002000001002003004005000001002003004000001002003004000001002003004000001002003004000001002003

theorem valid : Carrier.Law rule 114 schedule :=
  Lift.checked (k:=113) (rs:=[3, 8, 13, 18, 23, 29, 32, 33, 35, 40, 41, 42, 49, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 3 rule :=
  Lift.compatible (k:=113) (rs:=[3, 8, 13, 18, 23, 29, 32, 33, 35, 40, 41, 42, 49, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 114 schedule 2577 (start 20) gridOrder5x57 := runOrder5x57

theorem grid : Lift.gate 114 13 20 frame split 12903
    (Carrier.stop 114 schedule gridOrder5x57) = true := by decide +kernel

theorem entered : Lift.Entry rule 12903 frame split :=
  Lift.gate_entry valid blank_chain grid

open Balance Reachability

theorem mass : Balance.test ⟨-16,-22,33,37⟩ 57 20 12903
    (Carrier.stop 114 schedule gridOrder5x57) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12903 ≤ 57 :=
  Balance.measured valid blank_chain mass p

theorem initial : Completion.check (Completion.make rule 57 (by decide) 0 .left) = true :=
  by decide +kernel

theorem every (M : Nat) (h : 57 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12903 frame ∧
      Highway (fun i => orbit v (12903+i)) (Lift.period 3) (twice frame.unit) :=
  Completion.every (B:=57) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) initial M h

#print axioms bounded
#print axioms every
end Order5x57
