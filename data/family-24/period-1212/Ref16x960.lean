import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x960 169 0xf01001101200000000100200000100000000000000100200300000100200300000100000000000100000000100000000000000100200300000000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 3491
#last_grid gridRef16x960 runRef16x960

namespace Ref16x960
def rule := Lift.literal 168 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 137, 138, 140, 141, 143, 144, 145, 147, 151, 155, 156, 157, 158, 160, 163, 164]
def split : Second.Split 14 := ⟨4,12,0,7,0,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0xf01001101200000000100200000100000000000000100200300000100200300000100000000000100000000100000000000000100200300000000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 137, 138, 140, 141, 143, 144, 145, 147, 151, 155, 156, 157, 158, 160, 163, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=168) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 137, 138, 140, 141, 143, 144, 145, 147, 151, 155, 156, 157, 158, 160, 163, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 3491 (start 22) gridRef16x960 := runRef16x960

theorem grid : Lift.gate 169 19 22 frame split 29543
    (Carrier.stop 169 schedule gridRef16x960) = true := by decide +kernel

theorem entered : Lift.Entry rule 29543 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-12,30,25⟩ 168 22 29543
    (Carrier.stop 169 schedule gridRef16x960) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29543 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29543 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 131, 135, 136, 137, 138, 140, 141, 143, 144, 145, 147, 151, 155, 156, 157, 158, 160, 163, 164]

theorem transferred : RawEntry witness split 29543 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29543 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29543 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=29543) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29543+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=29543) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29543 frame ∧
      Highway (fun i => orbit v (29543+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x960
