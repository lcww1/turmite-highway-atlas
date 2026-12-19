import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x256 213 0xf00000000100000100000100000100000100000000000100200300000100200000100200000000100000100200300400000000000000000000000000100200300000000000000100200300400500600700800000000000000100000100200300400000100000100200300000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 6787
#last_grid gridRef16x256 runRef16x256

namespace Ref16x256
def rule := Lift.literal 212 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 145, 147, 152, 154, 155, 156, 157, 166, 167, 168, 169, 173, 174, 175, 176, 177, 178, 179, 180, 185, 187, 188, 191, 194, 198, 199, 200, 202, 204, 206, 208, 210, 211]
def split : Second.Split 14 := ⟨1,4,1,10,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xf00000000100000100000100000100000100000000000100200300000100200000100200000000100000100200300400000000000000000000000000100200300000000000000100200300400500600700800000000000000100000100200300400000100000100200300000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 145, 147, 152, 154, 155, 156, 157, 166, 167, 168, 169, 173, 174, 175, 176, 177, 178, 179, 180, 185, 187, 188, 191, 194, 198, 199, 200, 202, 204, 206, 208, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=212) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 145, 147, 152, 154, 155, 156, 157, 166, 167, 168, 169, 173, 174, 175, 176, 177, 178, 179, 180, 185, 187, 188, 191, 194, 198, 199, 200, 202, 204, 206, 208, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 6787 (start 25) gridRef16x256 := runRef16x256

theorem grid : Lift.gate 213 13 25 frame split 53423
    (Carrier.stop 213 schedule gridRef16x256) = true := by decide +kernel

theorem entered : Lift.Entry rule 53423 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-12,38,34⟩ 212 25 53423
    (Carrier.stop 213 schedule gridRef16x256) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53423 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53423 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 145, 147, 152, 154, 155, 156, 157, 166, 167, 168, 169, 173, 174, 175, 176, 177, 178, 179, 180, 185, 187, 188, 191, 194, 198, 199, 200, 202, 204, 206, 208, 210, 211]

theorem transferred : RawEntry witness split 53423 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53423 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53423 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=53423) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53423+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=53423) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53423 frame ∧
      Highway (fun i => orbit v (53423+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x256
