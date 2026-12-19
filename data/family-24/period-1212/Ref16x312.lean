import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x312 235 0xf01000000000000100200300400500000100200000100200000000100000100200000100000000000000000000100000000000100000000100200000000100200300400000000000100000000100000100200300400000000100200300400000100000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 9671
#last_grid gridRef16x312 runRef16x312

namespace Ref16x312
def rule := Lift.literal 234 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 176, 177, 182, 184, 185, 187, 188, 189, 194, 195, 198, 199, 201, 202, 203, 205, 206, 207, 208, 209, 210, 212, 215, 217, 218, 221, 224, 230, 231, 232]
def split : Second.Split 14 := ⟨10,5,2,1,7,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xf01000000000000100200300400500000100200000100200000000100000100200000100000000000000000000100000000000100000000100200000000100200300400000000000100000000100000100200300400000000100200300400000100000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 176, 177, 182, 184, 185, 187, 188, 189, 194, 195, 198, 199, 201, 202, 203, 205, 206, 207, 208, 209, 210, 212, 215, 217, 218, 221, 224, 230, 231, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=234) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 176, 177, 182, 184, 185, 187, 188, 189, 194, 195, 198, 199, 201, 202, 203, 205, 206, 207, 208, 209, 210, 212, 215, 217, 218, 221, 224, 230, 231, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 9671 (start 17) gridRef16x312 := runRef16x312

theorem grid : Lift.gate 235 15 17 frame split 63383
    (Carrier.stop 235 schedule gridRef16x312) = true := by decide +kernel

theorem entered : Lift.Entry rule 63383 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-16,29,40⟩ 234 17 63383
    (Carrier.stop 235 schedule gridRef16x312) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63383 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63383 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 176, 177, 182, 184, 185, 187, 188, 189, 194, 195, 198, 199, 201, 202, 203, 205, 206, 207, 208, 209, 210, 212, 215, 217, 218, 221, 224, 230, 231, 232]

theorem transferred : RawEntry witness split 63383 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63383 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63383 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=63383) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63383+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=63383) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63383 frame ∧
      Highway (fun i => orbit v (63383+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x312
