import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x373 248 0xf01001101200000100000000100000100200300000100200300000100200000100000000100000000000100000100200300000100200000100000000000100000000000100000100200300000100200300000000100200000000100000100000100000100000000100000000100200300400000100000100000100200000100200000100200300400000100000000000000100200000100000100200000100200300400000000000100000000000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 10492
#last_grid gridRef16x373 runRef16x373

namespace Ref16x373
def rule := Lift.literal 247 [14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 176, 177, 179, 180, 182, 184, 186, 188, 189, 192, 193, 197, 201, 203, 204, 205, 207, 208, 209, 211, 214, 218, 220, 221, 222, 224, 225, 227, 230, 234, 238, 240, 241, 243]
def split : Second.Split 14 := ⟨1,11,13,10,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-16),.south⟩
def schedule := 0xf01001101200000100000000100000100200300000100200300000100200000100000000100000000000100000100200300000100200000100000000000100000000000100000100200300000100200300000000100200000000100000100000100000100000000100000000100200300400000100000100000100200000100200000100200300400000100000000000000100200000100000100200000100200300400000000000100000000000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 248 schedule :=
  Lift.checked (k:=247) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 176, 177, 179, 180, 182, 184, 186, 188, 189, 192, 193, 197, 201, 203, 204, 205, 207, 208, 209, 211, 214, 218, 220, 221, 222, 224, 225, 227, 230, 234, 238, 240, 241, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=247) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 176, 177, 179, 180, 182, 184, 186, 188, 189, 192, 193, 197, 201, 203, 204, 205, 207, 208, 209, 211, 214, 218, 220, 221, 222, 224, 225, 227, 230, 234, 238, 240, 241, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 248 schedule 10492 (start 23) gridRef16x373 := runRef16x373

theorem grid : Lift.gate 248 16 23 frame split 83501
    (Carrier.stop 248 schedule gridRef16x373) = true := by decide +kernel

theorem entered : Lift.Entry rule 83501 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-20,40,43⟩ 247 23 83501
    (Carrier.stop 248 schedule gridRef16x373) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83501 ≤ 247 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83501 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [14, 30, 46, 62, 78, 94, 95, 96, 97, 105, 109, 110, 111, 112, 113, 115, 117, 124, 125, 128, 131, 132, 133, 134, 136, 137, 138, 143, 146, 148, 151, 152, 153, 154, 156, 161, 164, 167, 169, 171, 176, 177, 179, 180, 182, 184, 186, 188, 189, 192, 193, 197, 201, 203, 204, 205, 207, 208, 209, 211, 214, 218, 220, 221, 222, 224, 225, 227, 230, 234, 238, 240, 241, 243]

theorem transferred : RawEntry witness split 83501 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83501 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83501 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=83501) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83501+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=83501) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 247 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83501 frame ∧
      Highway (fun i => orbit v (83501+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=247) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x373
