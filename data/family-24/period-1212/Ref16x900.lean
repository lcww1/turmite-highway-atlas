import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x900 215 0xf00000100000000100200300000100000000000000000000000100200300400000000100200000000000100000100200000100000000100000000000000000000100000000100000000100200300000000000000000100000000000000000100200300000000100000100200300400500600700000100000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 30 "" 16384 8158
#last_grid gridRef16x900 runRef16x900

namespace Ref16x900
def rule := Lift.literal 214 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 137, 145, 147, 148, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 179, 180, 182, 185, 187, 188, 189, 192, 193, 198, 199, 200, 201, 202, 203, 204, 206, 210, 211, 213]
def split : Second.Split 14 := ⟨7,4,14,4,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-12),.south⟩
def schedule := 0xf00000100000000100200300000100000000000000000000000100200300400000000100200000000000100000100200000100000000100000000000000000000100000000100000000100200300000000000000000100000000000000000100200300000000100000100200300400500600700000100000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 137, 145, 147, 148, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 179, 180, 182, 185, 187, 188, 189, 192, 193, 198, 199, 200, 201, 202, 203, 204, 206, 210, 211, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=214) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 137, 145, 147, 148, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 179, 180, 182, 185, 187, 188, 189, 192, 193, 198, 199, 200, 201, 202, 203, 204, 206, 210, 211, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 8158 (start 30) gridRef16x900 := runRef16x900

theorem grid : Lift.gate 215 19 30 frame split 64725
    (Carrier.stop 215 schedule gridRef16x900) = true := by decide +kernel

theorem entered : Lift.Entry rule 64725 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-19,43,39⟩ 214 30 64725
    (Carrier.stop 215 schedule gridRef16x900) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64725 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64725 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 137, 145, 147, 148, 152, 153, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 179, 180, 182, 185, 187, 188, 189, 192, 193, 198, 199, 200, 201, 202, 203, 204, 206, 210, 211, 213]

theorem transferred : RawEntry witness split 64725 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64725 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64725 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=64725) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64725+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=64725) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64725 frame ∧
      Highway (fun i => orbit v (64725+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x900
