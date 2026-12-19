import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x717 206 0xf00000000000000100000000000000100200000100200300000000100200300000100000000100200000000000100200000000000100000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 19 "" 16384 9369
#last_grid gridRef16x717 runRef16x717

namespace Ref16x717
def rule := Lift.literal 205 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 182, 184, 188, 189, 193, 196, 197, 198, 199, 201, 202, 203, 204]
def split : Second.Split 14 := ⟨8,4,2,3,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xf00000000000000100000000000000100200000100200300000000100200300000100000000100200000000000100200000000000100000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 182, 184, 188, 189, 193, 196, 197, 198, 199, 201, 202, 203, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=205) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 182, 184, 188, 189, 193, 196, 197, 198, 199, 201, 202, 203, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 9369 (start 19) gridRef16x717 := runRef16x717

theorem grid : Lift.gate 206 14 19 frame split 73351
    (Carrier.stop 206 schedule gridRef16x717) = true := by decide +kernel

theorem entered : Lift.Entry rule 73351 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-13,42,43⟩ 205 19 73351
    (Carrier.stop 206 schedule gridRef16x717) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73351 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73351 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 182, 184, 188, 189, 193, 196, 197, 198, 199, 201, 202, 203, 204]

theorem transferred : RawEntry witness split 73351 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73351 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73351 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73351) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73351+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73351) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73351 frame ∧
      Highway (fun i => orbit v (73351+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x717
