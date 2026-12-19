import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1020 191 0xf00000000100000000000100200000000000100000000000000100000000000000000000000100000100200000100000000000100000000000000100000100200000100000100000100200000100000000100200300000100000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 3769
#last_grid gridRef16x1020 runRef16x1020

namespace Ref16x1020
def rule := Lift.literal 190 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 153, 154, 155, 157, 158, 159, 161, 164, 166, 167, 168, 169, 170, 171, 172, 174, 175, 176, 177, 179, 180, 181, 184, 185, 186, 188, 189]
def split : Second.Split 14 := ⟨5,3,0,6,9,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xf00000000100000000000100200000000000100000000000000100000000000000000000000100000100200000100000000000100000000000000100000100200000100000100000100200000100000000100200300000100000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 153, 154, 155, 157, 158, 159, 161, 164, 166, 167, 168, 169, 170, 171, 172, 174, 175, 176, 177, 179, 180, 181, 184, 185, 186, 188, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=190) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 153, 154, 155, 157, 158, 159, 161, 164, 166, 167, 168, 169, 170, 171, 172, 174, 175, 176, 177, 179, 180, 181, 184, 185, 186, 188, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 3769 (start 21) gridRef16x1020 := runRef16x1020

theorem grid : Lift.gate 191 21 21 frame split 31919
    (Carrier.stop 191 schedule gridRef16x1020) = true := by decide +kernel

theorem entered : Lift.Entry rule 31919 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-14,32,27⟩ 190 21 31919
    (Carrier.stop 191 schedule gridRef16x1020) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31919 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31919 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 131, 133, 137, 138, 140, 143, 145, 147, 150, 152, 153, 154, 155, 157, 158, 159, 161, 164, 166, 167, 168, 169, 170, 171, 172, 174, 175, 176, 177, 179, 180, 181, 184, 185, 186, 188, 189]

theorem transferred : RawEntry witness split 31919 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31919 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31919 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31919) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31919+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=31919) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31919 frame ∧
      Highway (fun i => orbit v (31919+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1020
