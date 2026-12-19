import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x811 211 0xf00000100000100200300400000100200300000000000000100000100200000000000000100200300000000100000100000000000000100200300400500000000100000100000000100200000100000000000000100000100000100200300000100200300400500000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 32 "" 16384 7019
#last_grid gridRef16x811 runRef16x811

namespace Ref16x811
def rule := Lift.literal 210 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 151, 153, 155, 156, 157, 158, 160, 163, 164, 166, 168, 169, 175, 176, 177, 178, 180, 182, 183, 187, 188, 189, 190, 193, 195, 196, 197, 198, 202, 207, 209]
def split : Second.Split 14 := ⟨4,2,1,7,10,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xf00000100000100200300400000100200300000000000000100000100200000000000000100200300000000100000100000000000000100200300400500000000100000100000000100200000100000000000000100000100000100200300000100200300400500000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 151, 153, 155, 156, 157, 158, 160, 163, 164, 166, 168, 169, 175, 176, 177, 178, 180, 182, 183, 187, 188, 189, 190, 193, 195, 196, 197, 198, 202, 207, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 151, 153, 155, 156, 157, 158, 160, 163, 164, 166, 168, 169, 175, 176, 177, 178, 180, 182, 183, 187, 188, 189, 190, 193, 195, 196, 197, 198, 202, 207, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 7019 (start 32) gridRef16x811 := runRef16x811

theorem grid : Lift.gate 211 13 32 frame split 65987
    (Carrier.stop 211 schedule gridRef16x811) = true := by decide +kernel

theorem entered : Lift.Entry rule 65987 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-12,45,37⟩ 210 32 65987
    (Carrier.stop 211 schedule gridRef16x811) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65987 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65987 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 209 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 147, 151, 153, 155, 156, 157, 158, 160, 163, 164, 166, 168, 169, 175, 176, 177, 178, 180, 182, 183, 187, 188, 189, 190, 193, 195, 196, 197, 198, 202, 207, 209]

theorem transferred : RawEntry witness split 65987 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65987 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65987 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=65987) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65987+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=65987) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65987 frame ∧
      Highway (fun i => orbit v (65987+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x811
