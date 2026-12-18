import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder190 116 0xa00b00000100200300000000100000000100000100200000000000100000100000100000100000000000100200300400500600000000000100200000100200300400000000100200300000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1443
#last_grid gridOrder190 runOrder190

namespace Order190
def rule := Lift.literal 115 [9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 94, 96, 98, 99, 100, 103, 105, 106, 108, 109, 113]
def split : Second.Split 9 := ⟨4,4,9,2,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00000100200300000000100000000100000100200000000000100000100000100000100000000000100200300400500600000000000100200000100200300400000000100200300000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 116 schedule :=
  Lift.checked (k:=115) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 94, 96, 98, 99, 100, 103, 105, 106, 108, 109, 113]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=115) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 94, 96, 98, 99, 100, 103, 105, 106, 108, 109, 113]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 116 schedule 1443 (start 11) gridOrder190 := runOrder190

theorem grid : Lift.gate 116 13 11 frame split 14287
    (Carrier.stop 116 schedule gridOrder190) = true := by decide +kernel

theorem entered : Lift.Entry rule 14287 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,26⟩ 115 11 14287
    (Carrier.stop 116 schedule gridOrder190) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14287 ≤ 115 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14287 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 113 [9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 94, 96, 98, 99, 100, 103, 105, 106, 108, 109, 113]

theorem transferred : RawEntry witness split 14287 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14287 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14287 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14287) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14287+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14287) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 115 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14287 frame ∧
      Highway (fun i => orbit v (14287+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=115) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order190
