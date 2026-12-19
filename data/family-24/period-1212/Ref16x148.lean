import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x148 203 0xf01001101200000100200300000000000100000100000000000100000100200000000000000100000000100200300000100200000000100200300000000100000000000000000000100200300000100200300400000000000100000000000100200300000000000000000100000000000100200000100000100000100200000100000100000100200000000000100000100000100200300000000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 29 "" 16384 7301
#last_grid gridRef16x148 runRef16x148

namespace Ref16x148
def rule := Lift.literal 202 [14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 175, 176, 178, 179, 180, 181, 184, 186, 187, 188, 190, 192, 193, 194, 198]
def split : Second.Split 14 := ⟨11,3,1,0,9,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xf01001101200000100200300000000000100000100000000000100000100200000000000000100000000100200300000100200000000100200300000000100000000000000000000100200300000100200300400000000000100000000000100200300000000000000000100000000000100200000100000100000100200000100000100000100200000000000100000100000100200300000000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 175, 176, 178, 179, 180, 181, 184, 186, 187, 188, 190, 192, 193, 194, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=202) (rs:=[14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 175, 176, 178, 179, 180, 181, 184, 186, 187, 188, 190, 192, 193, 194, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 7301 (start 29) gridRef16x148 := runRef16x148

theorem grid : Lift.gate 203 13 29 frame split 64515
    (Carrier.stop 203 schedule gridRef16x148) = true := by decide +kernel

theorem entered : Lift.Entry rule 64515 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-16,38,41⟩ 202 29 64515
    (Carrier.stop 203 schedule gridRef16x148) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64515 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64515 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [14, 30, 46, 62, 78, 94, 96, 100, 101, 105, 107, 109, 110, 111, 114, 116, 118, 121, 123, 125, 128, 129, 130, 132, 133, 134, 135, 136, 140, 141, 142, 144, 145, 146, 151, 155, 156, 157, 158, 159, 160, 162, 163, 167, 168, 171, 175, 176, 178, 179, 180, 181, 184, 186, 187, 188, 190, 192, 193, 194, 198]

theorem transferred : RawEntry witness split 64515 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64515 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64515 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=64515) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64515+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=64515) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64515 frame ∧
      Highway (fun i => orbit v (64515+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x148
