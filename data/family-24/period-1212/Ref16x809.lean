import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x809 193 0xf00000100200300400500600700800000100200000100200300000100200000000000100200000100200000000000000100200300400500600700800900000100000100200300400500600700000000100000000000100000100200000100000000100200300400000000000000100000100200300000000100200000100200300400500600700000000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 16 "" 16384 4239
#last_grid gridRef16x809 runRef16x809

namespace Ref16x809
def rule := Lift.literal 192 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 110, 113, 114, 118, 120, 121, 122, 123, 128, 129, 131, 134, 136, 137, 138, 140, 141, 149, 151, 161, 162, 163, 164, 167, 170, 171, 172, 175, 179, 182, 191]
def split : Second.Split 14 := ⟨4,1,14,7,11,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xf00000100200300400500600700800000100200000100200300000100200000000000100200000100200000000000000100200300400500600700800900000100000100200300400500600700000000100000000000100000100200000100000000100200300400000000000000100000100200300000000100200000100200300400500600700000000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 110, 113, 114, 118, 120, 121, 122, 123, 128, 129, 131, 134, 136, 137, 138, 140, 141, 149, 151, 161, 162, 163, 164, 167, 170, 171, 172, 175, 179, 182, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=192) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 110, 113, 114, 118, 120, 121, 122, 123, 128, 129, 131, 134, 136, 137, 138, 140, 141, 149, 151, 161, 162, 163, 164, 167, 170, 171, 172, 175, 179, 182, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 4239 (start 16) gridRef16x809 := runRef16x809

theorem grid : Lift.gate 193 13 16 frame split 43927
    (Carrier.stop 193 schedule gridRef16x809) = true := by decide +kernel

theorem entered : Lift.Entry rule 43927 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,36,34⟩ 192 16 43927
    (Carrier.stop 193 schedule gridRef16x809) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43927 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43927 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 102, 110, 113, 114, 118, 120, 121, 122, 123, 128, 129, 131, 134, 136, 137, 138, 140, 141, 149, 151, 161, 162, 163, 164, 167, 170, 171, 172, 175, 179, 182, 191]

theorem transferred : RawEntry witness split 43927 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43927 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43927 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43927) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43927+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43927) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43927 frame ∧
      Highway (fun i => orbit v (43927+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x809
