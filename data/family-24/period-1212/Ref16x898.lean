import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x898 193 0xf00000100200300400000100200300000000100200000100000100200300400500600700800000100200300000000000000000000100000100000000100000100200300400500600700000000000000000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 3190
#last_grid gridRef16x898 runRef16x898

namespace Ref16x898
def rule := Lift.literal 192 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 141, 142, 143, 151, 153, 154, 156, 158, 159, 160, 161, 162, 163, 167, 176, 178, 181, 182, 186, 191]
def split : Second.Split 14 := ⟨7,5,1,4,7,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xf00000100200300400000100200300000000100200000100000100200300400500600700800000100200300000000000000000000100000100000000100000100200300400500600700000000000000000100000000000100200300400500000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 141, 142, 143, 151, 153, 154, 156, 158, 159, 160, 161, 162, 163, 167, 176, 178, 181, 182, 186, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 141, 142, 143, 151, 153, 154, 156, 158, 159, 160, 161, 162, 163, 167, 176, 178, 181, 182, 186, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 3190 (start 11) gridRef16x898 := runRef16x898

theorem grid : Lift.gate 193 13 11 frame split 33885
    (Carrier.stop 193 schedule gridRef16x898) = true := by decide +kernel

theorem entered : Lift.Entry rule 33885 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-21,28,35⟩ 192 11 33885
    (Carrier.stop 193 schedule gridRef16x898) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33885 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33885 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 135, 136, 137, 139, 140, 141, 142, 143, 151, 153, 154, 156, 158, 159, 160, 161, 162, 163, 167, 176, 178, 181, 182, 186, 191]

theorem transferred : RawEntry witness split 33885 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33885 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33885 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=33885) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33885+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=33885) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33885 frame ∧
      Highway (fun i => orbit v (33885+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x898
