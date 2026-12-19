import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x397 206 0xd00000100000000100000100200000000000000100200000100200000000000100200000100200300000000000000000100000000000000100200300400000000000000000100200300000000100200300400500000000100200000100000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 5303
#last_grid gridRef14x397 runRef14x397

namespace Ref14x397
def rule := Lift.literal 205 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 145, 148, 149, 155, 156, 160, 161, 162, 163, 164, 169, 170, 171, 172, 174, 175, 176, 177, 178, 182, 185, 186, 187, 190, 193, 194, 195, 196, 199, 201, 202, 204]
def split : Second.Split 12 := ⟨2,8,7,7,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00000100000000100000100200000000000000100200000100200000000000100200000100200300000000000000000100000000000000100200300400000000000000000100200300000000100200300400500000000100200000100000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 145, 148, 149, 155, 156, 160, 161, 162, 163, 164, 169, 170, 171, 172, 174, 175, 176, 177, 178, 182, 185, 186, 187, 190, 193, 194, 195, 196, 199, 201, 202, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=205) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 145, 148, 149, 155, 156, 160, 161, 162, 163, 164, 169, 170, 171, 172, 174, 175, 176, 177, 178, 182, 185, 186, 187, 190, 193, 194, 195, 196, 199, 201, 202, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 5303 (start 12) gridRef14x397 := runRef14x397

theorem grid : Lift.gate 206 13 12 frame split 42327
    (Carrier.stop 206 schedule gridRef14x397) = true := by decide +kernel

theorem entered : Lift.Entry rule 42327 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,31,34⟩ 205 12 42327
    (Carrier.stop 206 schedule gridRef14x397) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42327 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42327 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 145, 148, 149, 155, 156, 160, 161, 162, 163, 164, 169, 170, 171, 172, 174, 175, 176, 177, 178, 182, 185, 186, 187, 190, 193, 194, 195, 196, 199, 201, 202, 204]

theorem transferred : RawEntry witness split 42327 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42327 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42327 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=42327) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42327+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=42327) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42327 frame ∧
      Highway (fun i => orbit v (42327+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x397
