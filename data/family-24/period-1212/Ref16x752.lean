import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x752 172 0xf01000000000100000100200000000000000100000000100200000000000100200300400500600000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 4502
#last_grid gridRef16x752 runRef16x752

namespace Ref16x752
def rule := Lift.literal 171 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 152, 153, 154, 157, 158, 160, 161, 162, 163, 166, 168, 169]
def split : Second.Split 14 := ⟨8,1,12,3,11,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xf01000000000100000100200000000000000100000000100200000000000100200300400500600000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 152, 153, 154, 157, 158, 160, 161, 162, 163, 166, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=171) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 152, 153, 154, 157, 158, 160, 161, 162, 163, 166, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 4502 (start 20) gridRef16x752 := runRef16x752

theorem grid : Lift.gate 172 13 20 frame split 43921
    (Carrier.stop 172 schedule gridRef16x752) = true := by decide +kernel

theorem entered : Lift.Entry rule 43921 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,34,36⟩ 171 20 43921
    (Carrier.stop 172 schedule gridRef16x752) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43921 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43921 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 152, 153, 154, 157, 158, 160, 161, 162, 163, 166, 168, 169]

theorem transferred : RawEntry witness split 43921 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43921 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43921 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43921) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43921+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=43921) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43921 frame ∧
      Highway (fun i => orbit v (43921+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x752
