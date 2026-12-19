import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x494 171 0xf01000000100000000000000000000000100200000100200000000100200000100000100200000000000100000100200300400000000100000100000000000100000100200000100000000000100000000100200300000000000000100000000100200000100200300400000000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 2825
#last_grid gridRef16x494 runRef16x494

namespace Ref16x494
def rule := Lift.literal 170 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 153, 154, 157, 160, 161, 162, 163, 164, 165, 166, 168]
def split : Second.Split 14 := ⟨2,6,14,9,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf01000000100000000000000000000000100200000100200000000100200000100000100200000000000100000100200300400000000100000100000000000100000100200000100000000000100000000100200300000000000000100000000100200000100200300400000000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 153, 154, 157, 160, 161, 162, 163, 164, 165, 166, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=170) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 153, 154, 157, 160, 161, 162, 163, 164, 165, 166, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 2825 (start 11) gridRef16x494 := runRef16x494

theorem grid : Lift.gate 171 13 11 frame split 31295
    (Carrier.stop 171 schedule gridRef16x494) = true := by decide +kernel

theorem entered : Lift.Entry rule 31295 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,30,31⟩ 170 11 31295
    (Carrier.stop 171 schedule gridRef16x494) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31295 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31295 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 153, 154, 157, 160, 161, 162, 163, 164, 165, 166, 168]

theorem transferred : RawEntry witness split 31295 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31295 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31295 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31295) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31295+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31295) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31295 frame ∧
      Highway (fun i => orbit v (31295+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x494
