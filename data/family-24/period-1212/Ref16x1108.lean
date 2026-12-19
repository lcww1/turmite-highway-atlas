import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1108 232 0xf01001100000000100000000100000100200000100000100200300000000000100000000000000000000100200000100000100200000000000100200300400000000100200300000100000000100200000000000100200000000000100000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 19 "" 16384 11944
#last_grid gridRef16x1108 runRef16x1108

namespace Ref16x1108
def rule := Lift.literal 231 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 182, 184, 188, 189, 194, 195, 196, 199, 201, 204, 205, 206, 207, 208, 209, 211, 212, 213, 217, 219, 222, 224, 225, 227, 228]
def split : Second.Split 14 := ⟨5,8,13,6,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xf01001100000000100000000100000100200000100000100200300000000000100000000000000000000100200000100000100200000000000100200300400000000100200300000100000000100200000000000100200000000000100000100000100000000100200000000000000100000100200000000100200000100200000100000100200000100200300000000000100000000100000000000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 182, 184, 188, 189, 194, 195, 196, 199, 201, 204, 205, 206, 207, 208, 209, 211, 212, 213, 217, 219, 222, 224, 225, 227, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=231) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 182, 184, 188, 189, 194, 195, 196, 199, 201, 204, 205, 206, 207, 208, 209, 211, 212, 213, 217, 219, 222, 224, 225, 227, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 11944 (start 19) gridRef16x1108 := runRef16x1108

theorem grid : Lift.gate 232 13 19 frame split 77613
    (Carrier.stop 232 schedule gridRef16x1108) = true := by decide +kernel

theorem entered : Lift.Entry rule 77613 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-13,38,40⟩ 231 19 77613
    (Carrier.stop 232 schedule gridRef16x1108) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77613 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77613 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 126, 128, 129, 130, 132, 133, 135, 136, 137, 141, 144, 146, 149, 152, 153, 156, 158, 159, 160, 161, 164, 165, 167, 169, 171, 172, 173, 176, 177, 178, 181, 182, 184, 188, 189, 194, 195, 196, 199, 201, 204, 205, 206, 207, 208, 209, 211, 212, 213, 217, 219, 222, 224, 225, 227, 228]

theorem transferred : RawEntry witness split 77613 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77613 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77613 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=77613) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77613+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=77613) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77613 frame ∧
      Highway (fun i => orbit v (77613+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1108
