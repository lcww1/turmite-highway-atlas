import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x676 218 0xf01001101200000000100200300400500600000100000100000100200000100000000100000100200300400000100200300400500600700000000000000000000000000000000100200000100200300400000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 21 "" 16384 5358
#last_grid gridRef16x676 runRef16x676

namespace Ref16x676
def rule := Lift.literal 217 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 168, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 188, 193, 195, 196, 198, 201, 203, 205, 212, 213]
def split : Second.Split 14 := ⟨3,6,1,8,6,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf01001101200000000100200300400500600000100000100000100200000100000000100000100200300400000100200300400500600700000000000000000000000000000000100200000100200300400000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 168, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 188, 193, 195, 196, 198, 201, 203, 205, 212, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=217) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 168, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 188, 193, 195, 196, 198, 201, 203, 205, 212, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 5358 (start 21) gridRef16x676 := runRef16x676

theorem grid : Lift.gate 218 16 21 frame split 55778
    (Carrier.stop 218 schedule gridRef16x676) = true := by decide +kernel

theorem entered : Lift.Entry rule 55778 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-13,44,33⟩ 217 21 55778
    (Carrier.stop 218 schedule gridRef16x676) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55778 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55778 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 168, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 188, 193, 195, 196, 198, 201, 203, 205, 212, 213]

theorem transferred : RawEntry witness split 55778 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55778 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55778 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=55778) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55778+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=55778) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55778 frame ∧
      Highway (fun i => orbit v (55778+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x676
