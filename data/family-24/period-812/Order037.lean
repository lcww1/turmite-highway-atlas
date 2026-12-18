import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder037 141 0xa00000000100200300400000000100000100000000100000000000000100200300000000100200300000000000000000100000100000100000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 18 "" 16384 3724
#last_grid gridOrder037 runOrder037

namespace Order037
def rule := Lift.literal 140 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 105, 107, 109, 110, 111, 112, 113, 117, 118, 122, 123, 124, 125, 127, 128, 130, 132, 133, 138, 139]
def split : Second.Split 9 := ⟨0,3,7,6,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xa00000000100200300400000000100000100000000100000000000000100200300000000100200300000000000000000100000100000100000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 141 schedule :=
  Lift.checked (k:=140) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 105, 107, 109, 110, 111, 112, 113, 117, 118, 122, 123, 124, 125, 127, 128, 130, 132, 133, 138, 139]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=140) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 105, 107, 109, 110, 111, 112, 113, 117, 118, 122, 123, 124, 125, 127, 128, 130, 132, 133, 138, 139]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 141 schedule 3724 (start 18) gridOrder037 := runOrder037

theorem grid : Lift.gate 141 17 18 frame split 21733
    (Carrier.stop 141 schedule gridOrder037) = true := by decide +kernel

theorem entered : Lift.Entry rule 21733 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-17,28,26⟩ 140 18 21733
    (Carrier.stop 141 schedule gridOrder037) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21733 ≤ 140 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21733 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 139 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 105, 107, 109, 110, 111, 112, 113, 117, 118, 122, 123, 124, 125, 127, 128, 130, 132, 133, 138, 139]

theorem transferred : RawEntry witness split 21733 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21733 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21733 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21733) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21733+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21733) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 140 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21733 frame ∧
      Highway (fun i => orbit v (21733+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=140) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order037
