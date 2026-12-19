import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x885 222 0xf00000000100200300000100200000100200300000000000000100000000100200000000100200300000100200300400500600000000100200000100200000100000100000100000100000000100000100000100200000000000100000000100000000100000000100200300400000100000100000100000000100200000000100000000000000100200000000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 9418
#last_grid gridRef16x885 runRef16x885

namespace Ref16x885
def rule := Lift.literal 221 [14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 148, 153, 154, 156, 157, 159, 160, 162, 163, 164, 167, 169, 171, 172, 174, 176, 178, 180, 183, 186, 187, 194, 198, 199, 202, 203, 205, 206, 207, 208, 212, 215, 219, 220]
def split : Second.Split 14 := ⟨7,5,14,4,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,8),.west⟩
def schedule := 0xf00000000100200300000100200000100200300000000000000100000000100200000000100200300000100200300400500600000000100200000100200000100000100000100000100000000100000100000100200000000000100000000100000000100000000100200300400000100000100000100000000100200000000100000000000000100200000000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 148, 153, 154, 156, 157, 159, 160, 162, 163, 164, 167, 169, 171, 172, 174, 176, 178, 180, 183, 186, 187, 194, 198, 199, 202, 203, 205, 206, 207, 208, 212, 215, 219, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=221) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 148, 153, 154, 156, 157, 159, 160, 162, 163, 164, 167, 169, 171, 172, 174, 176, 178, 180, 183, 186, 187, 194, 198, 199, 202, 203, 205, 206, 207, 208, 212, 215, 219, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 9418 (start 25) gridRef16x885 := runRef16x885

theorem grid : Lift.gate 222 21 25 frame split 74820
    (Carrier.stop 222 schedule gridRef16x885) = true := by decide +kernel

theorem entered : Lift.Entry rule 74820 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-24,42,42⟩ 221 25 74820
    (Carrier.stop 222 schedule gridRef16x885) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74820 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74820 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [14, 30, 46, 62, 78, 93, 94, 96, 97, 101, 102, 103, 105, 106, 108, 110, 114, 115, 116, 117, 123, 125, 126, 127, 128, 129, 132, 133, 134, 135, 137, 138, 141, 142, 144, 146, 148, 153, 154, 156, 157, 159, 160, 162, 163, 164, 167, 169, 171, 172, 174, 176, 178, 180, 183, 186, 187, 194, 198, 199, 202, 203, 205, 206, 207, 208, 212, 215, 219, 220]

theorem transferred : RawEntry witness split 74820 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74820 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74820 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=74820) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74820+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=74820) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74820 frame ∧
      Highway (fun i => orbit v (74820+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x885
