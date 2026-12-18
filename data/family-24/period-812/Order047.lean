import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder047 138 0xa00b00c00d00e00f00000000000100200000000100200000000100000100200300400000100200000000000000100200300400000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 18 "" 16384 3212
#last_grid gridOrder047 runOrder047

namespace Order047
def rule := Lift.literal 137 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 111, 114, 119, 121, 122, 125, 126, 129, 130, 131]
def split : Second.Split 9 := ⟨0,4,7,6,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xa00b00c00d00e00f00000000000100200000000100200000000100000100200300400000100200000000000000100200300400000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 138 schedule :=
  Lift.checked (k:=137) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 111, 114, 119, 121, 122, 125, 126, 129, 130, 131]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=137) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 111, 114, 119, 121, 122, 125, 126, 129, 130, 131]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 138 schedule 3212 (start 18) gridOrder047 := runOrder047

theorem grid : Lift.gate 138 17 18 frame split 20681
    (Carrier.stop 138 schedule gridOrder047) = true := by decide +kernel

theorem entered : Lift.Entry rule 20681 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-17,28,26⟩ 137 18 20681
    (Carrier.stop 138 schedule gridOrder047) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20681 ≤ 137 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20681 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 131 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 108, 109, 110, 111, 114, 119, 121, 122, 125, 126, 129, 130, 131]

theorem transferred : RawEntry witness split 20681 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20681 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20681 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20681) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20681+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20681) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 137 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20681 frame ∧
      Highway (fun i => orbit v (20681+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=137) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order047
