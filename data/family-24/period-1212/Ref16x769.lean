import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x769 216 0xf01001101200000100000000000100200000000000100200000000000100000100200000100000100000000100200300000000000100000100000100000100200000100000100200000000000000000100200300400500600700000100200000000100000000100200300000000000100200000000000100200000000100200300400500600000000100200000000000000000100200300000100200000000000000100200000000000000000000100000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 19 "" 16384 9143
#last_grid gridRef16x769 runRef16x769

namespace Ref16x769
def rule := Lift.literal 215 [14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 211]
def split : Second.Split 14 := ⟨3,12,4,8,0,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-16),.east⟩
def schedule := 0xf01001101200000100000000000100200000000000100200000000000100000100200000100000100000000100200300000000000100000100000100000100200000100000100200000000000000000100200300400500600700000100200000000100000000100200300000000000100200000000000100200000000100200300400500600000000100200000000000000000100200300000100200000000000000100200000000000000000000100000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=215) (rs:=[14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 9143 (start 19) gridRef16x769 := runRef16x769

theorem grid : Lift.gate 216 22 19 frame split 88664
    (Carrier.stop 216 schedule gridRef16x769) = true := by decide +kernel

theorem entered : Lift.Entry rule 88664 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-26,39,51⟩ 215 19 88664
    (Carrier.stop 216 schedule gridRef16x769) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 88664 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 88664 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 211]

theorem transferred : RawEntry witness split 88664 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 88664 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 88664 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=88664) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (88664+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=88664) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 88664 frame ∧
      Highway (fun i => orbit v (88664+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x769
