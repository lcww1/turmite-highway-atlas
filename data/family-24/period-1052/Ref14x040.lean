import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x040 202 0xd00e00f01001100000100200000100000000000000100000000000000000000000000100000000000100200000000100000000000000100000000100200000100200000100200300400000000000100000000100000100200000100200000100000000100000100200300000100000100000000100200300000100000000000100000100000100200000100000100200000100200000100000100000000100200300400500600000100200000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 9465
#last_grid gridRef14x040 runRef14x040

namespace Ref14x040
def rule := Lift.literal 201 [12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 175, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 188, 189, 190, 191, 193, 196]
def split : Second.Split 12 := ⟨0,3,1,9,7,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,7),.west⟩
def schedule := 0xd00e00f01001100000100200000100000000000000100000000000000000000000000100000000000100200000000100000000000000100000000100200000100200000100200300400000000000100000000100000100200000100200000100000000100000100200300000100000100000000100200300000100000000000100000100000100200000100000100200000100200000100000100000000100200300400500600000100200000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 175, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 188, 189, 190, 191, 193, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=201) (rs:=[12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 175, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 188, 189, 190, 191, 193, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 9465 (start 26) gridRef14x040 := runRef14x040

theorem grid : Lift.gate 202 26 26 frame split 82170
    (Carrier.stop 202 schedule gridRef14x040) = true := by decide +kernel

theorem entered : Lift.Entry rule 82170 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-22,42,44⟩ 201 26 82170
    (Carrier.stop 202 schedule gridRef14x040) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82170 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82170 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [12, 26, 40, 54, 68, 83, 84, 87, 90, 97, 98, 100, 102, 105, 108, 110, 113, 115, 117, 118, 119, 121, 125, 126, 128, 130, 134, 136, 137, 139, 142, 145, 147, 148, 150, 151, 152, 157, 160, 163, 164, 166, 167, 168, 169, 171, 172, 175, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 188, 189, 190, 191, 193, 196]

theorem transferred : RawEntry witness split 82170 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82170 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82170 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=82170) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82170+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=82170) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 201 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82170 frame ∧
      Highway (fun i => orbit v (82170+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=201) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x040
