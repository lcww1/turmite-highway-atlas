import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x125 234 0xf01000000000000000100000100200000100200300400000100000000000100000100000000100000100200000100000100000100200000100000000000000100200300400500000100000100200000100200000000000000000000100200300000100200300400500000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 29 "" 16384 13982
#last_grid gridRef16x125 runRef16x125

namespace Ref16x125
def rule := Lift.literal 233 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 181, 184, 186, 192, 193, 194, 195, 197, 200, 202, 204, 207, 209, 210, 212, 214, 215, 216, 218, 223, 226, 228, 229, 230, 231]
def split : Second.Split 14 := ⟨11,4,9,0,8,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xf01000000000000000100000100200000100200300400000100000000000100000100000000100000100200000100000100000100200000100000000000000100200300400500000100000100200000100200000000000000000000100200300000100200300400500000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 181, 184, 186, 192, 193, 194, 195, 197, 200, 202, 204, 207, 209, 210, 212, 214, 215, 216, 218, 223, 226, 228, 229, 230, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=233) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 181, 184, 186, 192, 193, 194, 195, 197, 200, 202, 204, 207, 209, 210, 212, 214, 215, 216, 218, 223, 226, 228, 229, 230, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 13982 (start 29) gridRef16x125 := runRef16x125

theorem grid : Lift.gate 234 43 29 frame split 113342
    (Carrier.stop 234 schedule gridRef16x125) = true := by decide +kernel

theorem entered : Lift.Entry rule 113342 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-28,49,63⟩ 233 29 113342
    (Carrier.stop 234 schedule gridRef16x125) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 113342 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 113342 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 169, 173, 174, 175, 176, 177, 178, 181, 184, 186, 192, 193, 194, 195, 197, 200, 202, 204, 207, 209, 210, 212, 214, 215, 216, 218, 223, 226, 228, 229, 230, 231]

theorem transferred : RawEntry witness split 113342 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 113342 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 113342 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=113342) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (113342+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=113342) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 113342 frame ∧
      Highway (fun i => orbit v (113342+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x125
