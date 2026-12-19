import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x194 184 0xf01000000100200000100000100200000100000100000000100200000100000100200300400000100000100000100200300400000100200000000000000000100000000000100200000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 5262
#last_grid gridRef16x194 runRef16x194

namespace Ref16x194
def rule := Lift.literal 183 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 142, 143, 144, 145, 146, 149, 154, 156, 158, 163, 165, 168, 169, 171, 173, 176, 178, 181]
def split : Second.Split 14 := ⟨0,12,14,11,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf01000000100200000100000100200000100000100000000100200000100000100200300400000100000100000100200300400000100200000000000000000100000000000100200000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 142, 143, 144, 145, 146, 149, 154, 156, 158, 163, 165, 168, 169, 171, 173, 176, 178, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=183) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 142, 143, 144, 145, 146, 149, 154, 156, 158, 163, 165, 168, 169, 171, 173, 176, 178, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 5262 (start 25) gridRef16x194 := runRef16x194

theorem grid : Lift.gate 184 23 25 frame split 43625
    (Carrier.stop 184 schedule gridRef16x194) = true := by decide +kernel

theorem entered : Lift.Entry rule 43625 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-17,36,33⟩ 183 25 43625
    (Carrier.stop 184 schedule gridRef16x194) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43625 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43625 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 142, 143, 144, 145, 146, 149, 154, 156, 158, 163, 165, 168, 169, 171, 173, 176, 178, 181]

theorem transferred : RawEntry witness split 43625 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43625 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43625 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43625) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43625+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43625) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43625 frame ∧
      Highway (fun i => orbit v (43625+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x194
