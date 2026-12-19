import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x359 233 0xf01000000100200300000100000100200300000100200000100000100200000000000100200300000000000000100200300400000100200300000000000100200300000000000000100000100200300400000000000000000000100000000000000100000000100000100000100000000100200300000000000000000100200300000100200300400500000100000100200000000000000000100000000000100200000100000100200300000000100200000000000100200300000100000100200300000100000100200300000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 12217
#last_grid gridRef16x359 runRef16x359

namespace Ref16x359
def rule := Lift.literal 232 [14, 30, 46, 62, 78, 93, 95, 96, 100, 102, 106, 108, 112, 113, 114, 117, 118, 122, 124, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 146, 150, 151, 152, 153, 154, 158, 159, 161, 163, 165, 166, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 183, 185, 186, 187, 188, 192, 193, 194, 198, 203, 204, 205, 206, 210, 211, 212, 215, 217, 220, 224, 226, 230]
def split : Second.Split 14 := ⟨1,10,14,10,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-11),.south⟩
def schedule := 0xf01000000100200300000100000100200300000100200000100000100200000000000100200300000000000000100200300400000100200300000000000100200300000000000000100000100200300400000000000000000000100000000000000100000000100000100000100000000100200300000000000000000100200300000100200300400500000100000100200000000000000000100000000000100200000100000100200300000000100200000000000100200300000100000100200300000100000100200300000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[14, 30, 46, 62, 78, 93, 95, 96, 100, 102, 106, 108, 112, 113, 114, 117, 118, 122, 124, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 146, 150, 151, 152, 153, 154, 158, 159, 161, 163, 165, 166, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 183, 185, 186, 187, 188, 192, 193, 194, 198, 203, 204, 205, 206, 210, 211, 212, 215, 217, 220, 224, 226, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=232) (rs:=[14, 30, 46, 62, 78, 93, 95, 96, 100, 102, 106, 108, 112, 113, 114, 117, 118, 122, 124, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 146, 150, 151, 152, 153, 154, 158, 159, 161, 163, 165, 166, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 183, 185, 186, 187, 188, 192, 193, 194, 198, 203, 204, 205, 206, 210, 211, 212, 215, 217, 220, 224, 226, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 12217 (start 22) gridRef16x359 := runRef16x359

theorem grid : Lift.gate 233 20 22 frame split 83971
    (Carrier.stop 233 schedule gridRef16x359) = true := by decide +kernel

theorem entered : Lift.Entry rule 83971 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-19,41,37⟩ 232 22 83971
    (Carrier.stop 233 schedule gridRef16x359) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83971 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83971 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [14, 30, 46, 62, 78, 93, 95, 96, 100, 102, 106, 108, 112, 113, 114, 117, 118, 122, 124, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 146, 150, 151, 152, 153, 154, 158, 159, 161, 163, 165, 166, 168, 169, 170, 171, 173, 174, 175, 176, 177, 178, 183, 185, 186, 187, 188, 192, 193, 194, 198, 203, 204, 205, 206, 210, 211, 212, 215, 217, 220, 224, 226, 230]

theorem transferred : RawEntry witness split 83971 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83971 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83971 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=83971) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83971+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=83971) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83971 frame ∧
      Highway (fun i => orbit v (83971+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x359
