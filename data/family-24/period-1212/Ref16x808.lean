import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x808 207 0xf01001100000100000000100200000100000000000100200300400500600700800000100000000000100000100000100000100200000000100000000100000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 12 "" 16384 2731
#last_grid gridRef16x808 runRef16x808

namespace Ref16x808
def rule := Lift.literal 206 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 167, 168, 170, 171, 174, 176, 178, 180, 181, 182, 184, 193, 194, 195, 197, 200, 201, 203]
def split : Second.Split 14 := ⟨4,1,13,7,11,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xf01001100000100000000100200000100000000000100200300400500600700800000100000000000100000100000100000100200000000100000000100000100000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 167, 168, 170, 171, 174, 176, 178, 180, 181, 182, 184, 193, 194, 195, 197, 200, 201, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=206) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 167, 168, 170, 171, 174, 176, 178, 180, 181, 182, 184, 193, 194, 195, 197, 200, 201, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 2731 (start 12) gridRef16x808 := runRef16x808

theorem grid : Lift.gate 207 19 12 frame split 33464
    (Carrier.stop 207 schedule gridRef16x808) = true := by decide +kernel

theorem entered : Lift.Entry rule 33464 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,36,29⟩ 206 12 33464
    (Carrier.stop 207 schedule gridRef16x808) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33464 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33464 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 165, 167, 168, 170, 171, 174, 176, 178, 180, 181, 182, 184, 193, 194, 195, 197, 200, 201, 203]

theorem transferred : RawEntry witness split 33464 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33464 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33464 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=33464) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33464+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=33464) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33464 frame ∧
      Highway (fun i => orbit v (33464+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x808
