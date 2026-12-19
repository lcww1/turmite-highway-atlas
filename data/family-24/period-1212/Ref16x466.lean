import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x466 213 0xf01000000000000000100000000000100000000000000100000100000100000100200300000100200000000100200000000100200000000000100200300000100200300000100200300000000100000000000000000000100200300000100200300400000000000100000000000100200300000000000000000100000000000100200000100000100000100200000100000100000100200000000000100000100000100200300000000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 38 "" 16384 15946
#last_grid gridRef16x466 runRef16x466

namespace Ref16x466
def rule := Lift.literal 212 [14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 171, 175, 176, 177, 180, 181, 184, 185, 188, 192, 194, 196, 198, 199, 200, 201, 203, 204, 205, 207, 208, 209, 210]
def split : Second.Split 14 := ⟨9,7,13,2,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-16),.south⟩
def schedule := 0xf01000000000000000100000000000100000000000000100000100000100000100200300000100200000000100200000000100200000000000100200300000100200300000100200300000000100000000000000000000100200300000100200300400000000000100000000000100200300000000000000000100000000000100200000100000100000100200000100000100000100200000000000100000100000100200300000000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 171, 175, 176, 177, 180, 181, 184, 185, 188, 192, 194, 196, 198, 199, 200, 201, 203, 204, 205, 207, 208, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=212) (rs:=[14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 171, 175, 176, 177, 180, 181, 184, 185, 188, 192, 194, 196, 198, 199, 200, 201, 203, 204, 205, 207, 208, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 15946 (start 38) gridRef16x466 := runRef16x466

theorem grid : Lift.gate 213 14 38 frame split 124273
    (Carrier.stop 213 schedule gridRef16x466) = true := by decide +kernel

theorem entered : Lift.Entry rule 124273 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-34,-18,52,50⟩ 212 38 124273
    (Carrier.stop 213 schedule gridRef16x466) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 124273 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 124273 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 171, 175, 176, 177, 180, 181, 184, 185, 188, 192, 194, 196, 198, 199, 200, 201, 203, 204, 205, 207, 208, 209, 210]

theorem transferred : RawEntry witness split 124273 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 124273 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 124273 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=124273) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (124273+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=124273) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 124273 frame ∧
      Highway (fun i => orbit v (124273+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x466
