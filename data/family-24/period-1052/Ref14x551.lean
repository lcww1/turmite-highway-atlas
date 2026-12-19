import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x551 213 0xd00000100200000100000000100200000000100200300000100000100000100200300400500600000100200300400500000000000100000000000000100000100200000100200000100200300000000100000000000100200300000100200000100000100200300000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 5361
#last_grid gridRef14x551 runRef14x551

namespace Ref14x551
def rule := Lift.literal 212 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 173, 174, 175, 176, 178, 179, 180, 186, 193, 195, 197, 201, 202, 205, 206, 208, 211]
def split : Second.Split 12 := ⟨6,1,7,3,9,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00000100200000100000000100200000000100200300000100000100000100200300400500600000100200300400500000000000100000000000000100000100200000100200000100200300000000100000000000100200300000100200000100000100200300000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 173, 174, 175, 176, 178, 179, 180, 186, 193, 195, 197, 201, 202, 205, 206, 208, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=212) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 173, 174, 175, 176, 178, 179, 180, 186, 193, 195, 197, 201, 202, 205, 206, 208, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 5361 (start 16) gridRef14x551 := runRef14x551

theorem grid : Lift.gate 213 14 16 frame split 39599
    (Carrier.stop 213 schedule gridRef14x551) = true := by decide +kernel

theorem entered : Lift.Entry rule 39599 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-21,34,34⟩ 212 16 39599
    (Carrier.stop 213 schedule gridRef14x551) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39599 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39599 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 173, 174, 175, 176, 178, 179, 180, 186, 193, 195, 197, 201, 202, 205, 206, 208, 211]

theorem transferred : RawEntry witness split 39599 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39599 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39599 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39599) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39599+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39599) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39599 frame ∧
      Highway (fun i => orbit v (39599+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x551
