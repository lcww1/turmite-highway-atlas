import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x984 211 0xf00000000000000100200300000100000100000100000100200300400500600000100200300000000000000000000000100000000000000100200000000100200300400500000000100000100000000000100000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 7885
#last_grid gridRef16x984 runRef16x984

namespace Ref16x984
def rule := Lift.literal 210 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 157, 158, 159, 161, 163, 164, 170, 171, 174, 175, 176, 177, 179, 180, 181, 182, 183, 184, 185, 189, 196, 198, 200, 202, 206, 207, 208, 209]
def split : Second.Split 14 := ⟨6,12,5,5,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,4),.east⟩
def schedule := 0xf00000000000000100200300000100000100000100000100200300400500600000100200300000000000000000000000100000000000000100200000000100200300400500000000100000100000000000100000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 157, 158, 159, 161, 163, 164, 170, 171, 174, 175, 176, 177, 179, 180, 181, 182, 183, 184, 185, 189, 196, 198, 200, 202, 206, 207, 208, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=210) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 157, 158, 159, 161, 163, 164, 170, 171, 174, 175, 176, 177, 179, 180, 181, 182, 183, 184, 185, 189, 196, 198, 200, 202, 206, 207, 208, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 7885 (start 24) gridRef16x984 := runRef16x984

theorem grid : Lift.gate 211 36 24 frame split 71656
    (Carrier.stop 211 schedule gridRef16x984) = true := by decide +kernel

theorem entered : Lift.Entry rule 71656 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-20,41,46⟩ 210 24 71656
    (Carrier.stop 211 schedule gridRef16x984) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71656 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71656 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 209 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 157, 158, 159, 161, 163, 164, 170, 171, 174, 175, 176, 177, 179, 180, 181, 182, 183, 184, 185, 189, 196, 198, 200, 202, 206, 207, 208, 209]

theorem transferred : RawEntry witness split 71656 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71656 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71656 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=71656) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71656+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=71656) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71656 frame ∧
      Highway (fun i => orbit v (71656+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x984
