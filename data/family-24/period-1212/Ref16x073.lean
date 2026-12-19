import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x073 207 0xf00000000000000100200000100200300000000100200000100200000000100200300400500600000000100200300400500600700000100200000000100200300000000100000000000000000000100200300000100200300400000000000100000000000100200300000000000000000100000000000100200000100000100000100200000100000100000100200000000000100000100000100200300000000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 29 "" 16384 6013
#last_grid gridRef16x073 runRef16x073

namespace Ref16x073
def rule := Lift.literal 206 [14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 179, 180, 187, 188, 191, 194, 195, 199, 202, 203, 204, 205]
def split : Second.Split 14 := ⟨11,8,1,0,4,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xf00000000000000100200000100200300000000100200000100200000000100200300400500600000000100200300400500600700000100200000000100200300000000100000000000000000000100200300000100200300400000000000100000000000100200300000000000000000100000000000100200000100000100000100200000100000100000100200000000000100000100000100200300000000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 179, 180, 187, 188, 191, 194, 195, 199, 202, 203, 204, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=206) (rs:=[14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 179, 180, 187, 188, 191, 194, 195, 199, 202, 203, 204, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 6013 (start 29) gridRef16x073 := runRef16x073

theorem grid : Lift.gate 207 13 29 frame split 60255
    (Carrier.stop 207 schedule gridRef16x073) = true := by decide +kernel

theorem entered : Lift.Entry rule 60255 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-16,39,41⟩ 206 29 60255
    (Carrier.stop 207 schedule gridRef16x073) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60255 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60255 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 179, 180, 187, 188, 191, 194, 195, 199, 202, 203, 204, 205]

theorem transferred : RawEntry witness split 60255 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60255 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60255 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=60255) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60255+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=60255) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60255 frame ∧
      Highway (fun i => orbit v (60255+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x073
