import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x360 235 0xf00000000100200300000100200000100200300400000000100200000000000100200300400500600700000000100200300000000000000000000000100000000100200300000000000100200300400500000000000000000000100000100200000000000000000100000100000100000000100000100200000100200300000100000000100200300000000000000100000100200000000000000000100000000000100000000100200300000100200000000100200000000100200000100000000000000100200300400500600000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 32 "" 16384 16619
#last_grid gridRef16x360 runRef16x360

namespace Ref16x360
def rule := Lift.literal 234 [14, 30, 46, 62, 78, 94, 97, 104, 105, 106, 107, 109, 112, 113, 116, 117, 120, 124, 125, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 147, 148, 150, 154, 157, 159, 160, 162, 164, 166, 167, 168, 169, 170, 173, 175, 176, 177, 178, 179, 180, 186, 187, 188, 192, 193, 195, 196, 197, 198, 199, 200, 201, 205, 206, 214, 215, 216, 219, 220, 225, 228, 232, 233]
def split : Second.Split 14 := ⟨1,11,0,10,1,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,21),.west⟩
def schedule := 0xf00000000100200300000100200000100200300400000000100200000000000100200300400500600700000000100200300000000000000000000000100000000100200300000000000100200300400500000000000000000000100000100200000000000000000100000100000100000000100000100200000100200300000100000000100200300000000000000100000100200000000000000000100000000000100000000100200300000100200000000100200000000100200000100000000000000100200300400500600000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[14, 30, 46, 62, 78, 94, 97, 104, 105, 106, 107, 109, 112, 113, 116, 117, 120, 124, 125, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 147, 148, 150, 154, 157, 159, 160, 162, 164, 166, 167, 168, 169, 170, 173, 175, 176, 177, 178, 179, 180, 186, 187, 188, 192, 193, 195, 196, 197, 198, 199, 200, 201, 205, 206, 214, 215, 216, 219, 220, 225, 228, 232, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=234) (rs:=[14, 30, 46, 62, 78, 94, 97, 104, 105, 106, 107, 109, 112, 113, 116, 117, 120, 124, 125, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 147, 148, 150, 154, 157, 159, 160, 162, 164, 166, 167, 168, 169, 170, 173, 175, 176, 177, 178, 179, 180, 186, 187, 188, 192, 193, 195, 196, 197, 198, 199, 200, 201, 205, 206, 214, 215, 216, 219, 220, 225, 228, 232, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 16619 (start 32) gridRef16x360 := runRef16x360

theorem grid : Lift.gate 235 19 32 frame split 128590
    (Carrier.stop 235 schedule gridRef16x360) = true := by decide +kernel

theorem entered : Lift.Entry rule 128590 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-19,51,48⟩ 234 32 128590
    (Carrier.stop 235 schedule gridRef16x360) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 128590 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 128590 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [14, 30, 46, 62, 78, 94, 97, 104, 105, 106, 107, 109, 112, 113, 116, 117, 120, 124, 125, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 141, 142, 143, 147, 148, 150, 154, 157, 159, 160, 162, 164, 166, 167, 168, 169, 170, 173, 175, 176, 177, 178, 179, 180, 186, 187, 188, 192, 193, 195, 196, 197, 198, 199, 200, 201, 205, 206, 214, 215, 216, 219, 220, 225, 228, 232, 233]

theorem transferred : RawEntry witness split 128590 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 128590 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 128590 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=128590) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (128590+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=128590) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 128590 frame ∧
      Highway (fun i => orbit v (128590+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x360
