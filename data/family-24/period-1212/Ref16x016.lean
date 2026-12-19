import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x016 234 0xf00000100000000000000100000100200300000100200000100000000000100200000100200000000100200300000100000100200000100200300400500600000000100000000100200300000100200000100000100000000000000100000000100200300000100000000100200300000000000100000100200300000100000000100200000100200000100000000000000100200300000000100200300400500000000000100000000000100200300400000100200300400500000100200000000000100000000100200300400000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 19 "" 16384 9476
#last_grid gridRef16x016 runRef16x016

namespace Ref16x016
def rule := Lift.literal 233 [14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 178, 180, 183, 187, 188, 190, 191, 198, 201, 203, 207, 208, 211, 214, 215, 216, 218, 221, 225, 227, 228, 229, 230, 232]
def split : Second.Split 14 := ⟨11,11,13,0,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-5),.east⟩
def schedule := 0xf00000100000000000000100000100200300000100200000100000000000100200000100200000000100200300000100000100200000100200300400500600000000100000000100200300000100200000100000100000000000000100000000100200300000100000000100200300000000000100000100200300000100000000100200000100200000100000000000000100200300000000100200300400500000000000100000000000100200300400000100200300400500000100200000000000100000000100200300400000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 178, 180, 183, 187, 188, 190, 191, 198, 201, 203, 207, 208, 211, 214, 215, 216, 218, 221, 225, 227, 228, 229, 230, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=233) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 178, 180, 183, 187, 188, 190, 191, 198, 201, 203, 207, 208, 211, 214, 215, 216, 218, 221, 225, 227, 228, 229, 230, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 9476 (start 19) gridRef16x016 := runRef16x016

theorem grid : Lift.gate 234 28 19 frame split 67286
    (Carrier.stop 234 schedule gridRef16x016) = true := by decide +kernel

theorem entered : Lift.Entry rule 67286 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-21,36,35⟩ 233 19 67286
    (Carrier.stop 234 schedule gridRef16x016) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67286 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67286 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [14, 30, 46, 62, 78, 93, 94, 96, 101, 102, 104, 105, 106, 109, 115, 120, 121, 122, 124, 125, 126, 132, 133, 137, 138, 139, 140, 142, 145, 148, 149, 151, 155, 157, 158, 159, 163, 164, 166, 170, 171, 173, 174, 175, 176, 178, 180, 183, 187, 188, 190, 191, 198, 201, 203, 207, 208, 211, 214, 215, 216, 218, 221, 225, 227, 228, 229, 230, 232]

theorem transferred : RawEntry witness split 67286 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67286 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67286 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67286) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67286+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67286) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67286 frame ∧
      Highway (fun i => orbit v (67286+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x016
