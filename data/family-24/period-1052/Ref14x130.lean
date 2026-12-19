import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x130 172 0xd00000000100000100200000000100200000000100000100200300400500600000000100200000000100200300000000000000100200300400000000100000000100200300000000100000000000100200300400000100200300400000000000000000100000000100200000100000100200000100200000000100000100200300000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 7438
#last_grid gridRef14x130 runRef14x130

namespace Ref14x130
def rule := Lift.literal 171 [12, 26, 40, 54, 68, 81, 84, 85, 89, 91, 92, 95, 98, 100, 103, 104, 106, 107, 108, 109, 110, 115, 120, 121, 122, 124, 125, 129, 130, 132, 133, 138, 139, 140, 141, 145, 146, 149, 150, 157, 159, 160, 163, 164, 167, 169, 170]
def split : Second.Split 12 := ⟨0,10,0,9,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,15),.north⟩
def schedule := 0xd00000000100000100200000000100200000000100000100200300400500600000000100200000000100200300000000000000100200300400000000100000000100200300000000100000000000100200300400000100200300400000000000000000100000000100200000100000100200000100200000000100000100200300000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[12, 26, 40, 54, 68, 81, 84, 85, 89, 91, 92, 95, 98, 100, 103, 104, 106, 107, 108, 109, 110, 115, 120, 121, 122, 124, 125, 129, 130, 132, 133, 138, 139, 140, 141, 145, 146, 149, 150, 157, 159, 160, 163, 164, 167, 169, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=171) (rs:=[12, 26, 40, 54, 68, 81, 84, 85, 89, 91, 92, 95, 98, 100, 103, 104, 106, 107, 108, 109, 110, 115, 120, 121, 122, 124, 125, 129, 130, 132, 133, 138, 139, 140, 141, 145, 146, 149, 150, 157, 159, 160, 163, 164, 167, 169, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 7438 (start 28) gridRef14x130 := runRef14x130

theorem grid : Lift.gate 172 17 28 frame split 66239
    (Carrier.stop 172 schedule gridRef14x130) = true := by decide +kernel

theorem entered : Lift.Entry rule 66239 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-17,48,38⟩ 171 28 66239
    (Carrier.stop 172 schedule gridRef14x130) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66239 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66239 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [12, 26, 40, 54, 68, 81, 84, 85, 89, 91, 92, 95, 98, 100, 103, 104, 106, 107, 108, 109, 110, 115, 120, 121, 122, 124, 125, 129, 130, 132, 133, 138, 139, 140, 141, 145, 146, 149, 150, 157, 159, 160, 163, 164, 167, 169, 170]

theorem transferred : RawEntry witness split 66239 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66239 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66239 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=66239) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66239+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=66239) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66239 frame ∧
      Highway (fun i => orbit v (66239+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x130
