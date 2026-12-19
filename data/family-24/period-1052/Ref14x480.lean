import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x480 186 0xd00e00f00000000000100000000000000000100000100200000000000100200000000000100000100200300000000000100200300400500600000000000100000000000000100200000100200000100200000100000100200300000000000100000100200000000100200000000000100200300000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 4497
#last_grid gridRef14x480 runRef14x480

namespace Ref14x480
def rule := Lift.literal 185 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 117, 118, 121, 123, 124, 125, 129, 131, 134, 137, 140, 141, 142, 143, 145, 146, 147, 154, 155, 156, 160, 162, 163, 164, 167, 168, 169, 172, 174, 175, 176, 177, 178, 180, 181, 182]
def split : Second.Split 12 := ⟨3,3,12,6,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00f00000000000100000000000000000100000100200000000000100200000000000100000100200300000000000100200300400500600000000000100000000000000100200000100200000100200000100000100200300000000000100000100200000000100200000000000100200300000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 117, 118, 121, 123, 124, 125, 129, 131, 134, 137, 140, 141, 142, 143, 145, 146, 147, 154, 155, 156, 160, 162, 163, 164, 167, 168, 169, 172, 174, 175, 176, 177, 178, 180, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=185) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 117, 118, 121, 123, 124, 125, 129, 131, 134, 137, 140, 141, 142, 143, 145, 146, 147, 154, 155, 156, 160, 162, 163, 164, 167, 168, 169, 172, 174, 175, 176, 177, 178, 180, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 4497 (start 15) gridRef14x480 := runRef14x480

theorem grid : Lift.gate 186 13 15 frame split 39583
    (Carrier.stop 186 schedule gridRef14x480) = true := by decide +kernel

theorem entered : Lift.Entry rule 39583 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-20,33,33⟩ 185 15 39583
    (Carrier.stop 186 schedule gridRef14x480) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39583 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39583 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 117, 118, 121, 123, 124, 125, 129, 131, 134, 137, 140, 141, 142, 143, 145, 146, 147, 154, 155, 156, 160, 162, 163, 164, 167, 168, 169, 172, 174, 175, 176, 177, 178, 180, 181, 182]

theorem transferred : RawEntry witness split 39583 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39583 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39583 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39583) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39583+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39583) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39583 frame ∧
      Highway (fun i => orbit v (39583+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x480
