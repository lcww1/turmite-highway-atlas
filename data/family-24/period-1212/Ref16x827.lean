import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x827 253 0xf01001101201301400000100200300400500600700800900a00b00c00d00e00000100000100000000100000100000100000000000100200300000100200000100000100000000100200300000100200000000000100200000000100200300400500600700800000100000000100000100200300400500600000100200000000100000100200000000100200000100000100200300000000000100000100200300000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 29 "" 16384 14682
#last_grid gridRef16x827 runRef16x827

namespace Ref16x827
def rule := Lift.literal 252 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 162, 163, 166, 168, 169, 172, 179, 181, 182, 184, 193, 194, 197, 198, 199, 202, 206, 207, 209, 211, 214, 218, 219, 220, 222, 224, 226, 227, 229, 231, 246]
def split : Second.Split 14 := ⟨7,9,12,4,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-16),.south⟩
def schedule := 0xf01001101201301400000100200300400500600700800900a00b00c00d00e00000100000100000000100000100000100000000000100200300000100200000100000100000000100200300000100200000000000100200000000100200300400500600700800000100000000100000100200300400500600000100200000000100000100200000000100200000100000100200300000000000100000100200300000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 253 schedule :=
  Lift.checked (k:=252) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 162, 163, 166, 168, 169, 172, 179, 181, 182, 184, 193, 194, 197, 198, 199, 202, 206, 207, 209, 211, 214, 218, 219, 220, 222, 224, 226, 227, 229, 231, 246]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=252) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 162, 163, 166, 168, 169, 172, 179, 181, 182, 184, 193, 194, 197, 198, 199, 202, 206, 207, 209, 211, 214, 218, 219, 220, 222, 224, 226, 227, 229, 231, 246]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 253 schedule 14682 (start 29) gridRef16x827 := runRef16x827

theorem grid : Lift.gate 253 13 29 frame split 103393
    (Carrier.stop 253 schedule gridRef16x827) = true := by decide +kernel

theorem entered : Lift.Entry rule 103393 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-17,49,41⟩ 252 29 103393
    (Carrier.stop 253 schedule gridRef16x827) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 103393 ≤ 252 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 103393 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 162, 163, 166, 168, 169, 172, 179, 181, 182, 184, 193, 194, 197, 198, 199, 202, 206, 207, 209, 211, 214, 218, 219, 220, 222, 224, 226, 227, 229, 231]

theorem transferred : RawEntry witness split 103393 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 103393 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 103393 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=103393) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (103393+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=103393) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 252 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 103393 frame ∧
      Highway (fun i => orbit v (103393+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=252) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x827
