import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x345 210 0xf00000100000000100200000000100000000000000000000100000000100000100200000000000100200000100200300000000100200000100000000000100200300400500000000000100000000100000000100200300400000000100200300400000100000100000100000000000100000100000000100200300400500000100200000000100200000000000100000100000100200000000000000000100200300000100200000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 9141
#last_grid gridRef16x345 runRef16x345

namespace Ref16x345
def rule := Lift.literal 209 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 101, 105, 106, 107, 108, 109, 112, 114, 116, 117, 118, 121, 122, 125, 131, 132, 134, 136, 137, 138, 140, 142, 144, 149, 150, 155, 156, 158, 159, 161, 162, 163, 169, 170, 171, 173, 176, 177, 181, 184, 185, 186, 189, 191, 192, 194, 195, 196, 197, 198, 199, 201, 202, 205, 206, 208]
def split : Second.Split 14 := ⟨10,2,14,1,10,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xf00000100000000100200000000100000000000000000000100000000100000100200000000000100200000100200300000000100200000100000000000100200300400500000000000100000000100000000100200300400000000100200300400000100000100000100000000000100000100000000100200300400500000100200000000100200000000000100000100000100200000000000000000100200300000100200000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 101, 105, 106, 107, 108, 109, 112, 114, 116, 117, 118, 121, 122, 125, 131, 132, 134, 136, 137, 138, 140, 142, 144, 149, 150, 155, 156, 158, 159, 161, 162, 163, 169, 170, 171, 173, 176, 177, 181, 184, 185, 186, 189, 191, 192, 194, 195, 196, 197, 198, 199, 201, 202, 205, 206, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=209) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 101, 105, 106, 107, 108, 109, 112, 114, 116, 117, 118, 121, 122, 125, 131, 132, 134, 136, 137, 138, 140, 142, 144, 149, 150, 155, 156, 158, 159, 161, 162, 163, 169, 170, 171, 173, 176, 177, 181, 184, 185, 186, 189, 191, 192, 194, 195, 196, 197, 198, 199, 201, 202, 205, 206, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 9141 (start 22) gridRef16x345 := runRef16x345

theorem grid : Lift.gate 210 13 22 frame split 73087
    (Carrier.stop 210 schedule gridRef16x345) = true := by decide +kernel

theorem entered : Lift.Entry rule 73087 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-22,39,43⟩ 209 22 73087
    (Carrier.stop 210 schedule gridRef16x345) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73087 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73087 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 101, 105, 106, 107, 108, 109, 112, 114, 116, 117, 118, 121, 122, 125, 131, 132, 134, 136, 137, 138, 140, 142, 144, 149, 150, 155, 156, 158, 159, 161, 162, 163, 169, 170, 171, 173, 176, 177, 181, 184, 185, 186, 189, 191, 192, 194, 195, 196, 197, 198, 199, 201, 202, 205, 206, 208]

theorem transferred : RawEntry witness split 73087 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73087 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73087 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73087) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73087+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=73087) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73087 frame ∧
      Highway (fun i => orbit v (73087+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x345
