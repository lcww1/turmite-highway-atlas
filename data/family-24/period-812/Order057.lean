import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder057 147 0xa00b00c00000100000100200300400500000000100200300000000000100000100000000000100200300400000100200000100200300000000000100200300400000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 18 "" 16384 5964
#last_grid gridOrder057 runOrder057

namespace Order057
def rule := Lift.literal 146 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 114, 117, 122, 123, 124, 126, 128, 129, 130, 134, 135, 141, 143]
def split : Second.Split 9 := ⟨0,5,7,6,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xa00b00c00000100000100200300400500000000100200300000000000100000100000000000100200300400000100200000100200300000000000100200300400000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 114, 117, 122, 123, 124, 126, 128, 129, 130, 134, 135, 141, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=146) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 114, 117, 122, 123, 124, 126, 128, 129, 130, 134, 135, 141, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 5964 (start 18) gridOrder057 := runOrder057

theorem grid : Lift.gate 147 22 18 frame split 36413
    (Carrier.stop 147 schedule gridOrder057) = true := by decide +kernel

theorem entered : Lift.Entry rule 36413 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-22,34,36⟩ 146 18 36413
    (Carrier.stop 147 schedule gridOrder057) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36413 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36413 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 114, 117, 122, 123, 124, 126, 128, 129, 130, 134, 135, 141, 143]

theorem transferred : RawEntry witness split 36413 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36413 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36413 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=36413) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36413+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=36413) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36413 frame ∧
      Highway (fun i => orbit v (36413+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order057
