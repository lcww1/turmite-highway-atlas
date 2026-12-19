import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x675 238 0xf00000100200000100000000100200300000100200000000100200300400000100000100200000100000000100000100200000000000000100200000100200000000100000100200300000000100200000000000100000000100200300000100200000100000100200000000000100200000000000000100200000100000100200000000000000000100200300400000100000100200300400000000000100000000100200000000100000000100200000000000000100000000100000100200000100200300400000000100200300000000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 16675
#last_grid gridRef16x675 runRef16x675

namespace Ref16x675
def rule := Lift.literal 237 [14, 30, 46, 62, 78, 96, 97, 98, 99, 103, 104, 109, 112, 114, 115, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 133, 134, 135, 140, 142, 147, 148, 149, 150, 151, 154, 156, 159, 160, 161, 162, 165, 166, 167, 170, 172, 175, 179, 180, 182, 183, 184, 187, 188, 192, 194, 195, 198, 201, 202, 203, 204, 207, 209, 210, 212, 215, 217, 222, 223, 226, 230, 231, 233, 236]
def split : Second.Split 14 := ⟨8,6,14,3,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-22),.east⟩
def schedule := 0xf00000100200000100000000100200300000100200000000100200300400000100000100200000100000000100000100200000000000000100200000100200000000100000100200300000000100200000000000100000000100200300000100200000100000100200000000000100200000000000000100200000100000100200000000000000000100200300400000100000100200300400000000000100000000100200000000100000000100200000000000000100000000100000100200000100200300400000000100200300000000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[14, 30, 46, 62, 78, 96, 97, 98, 99, 103, 104, 109, 112, 114, 115, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 133, 134, 135, 140, 142, 147, 148, 149, 150, 151, 154, 156, 159, 160, 161, 162, 165, 166, 167, 170, 172, 175, 179, 180, 182, 183, 184, 187, 188, 192, 194, 195, 198, 201, 202, 203, 204, 207, 209, 210, 212, 215, 217, 222, 223, 226, 230, 231, 233, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=237) (rs:=[14, 30, 46, 62, 78, 96, 97, 98, 99, 103, 104, 109, 112, 114, 115, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 133, 134, 135, 140, 142, 147, 148, 149, 150, 151, 154, 156, 159, 160, 161, 162, 165, 166, 167, 170, 172, 175, 179, 180, 182, 183, 184, 187, 188, 192, 194, 195, 198, 201, 202, 203, 204, 207, 209, 210, 212, 215, 217, 222, 223, 226, 230, 231, 233, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 16675 (start 26) gridRef16x675 := runRef16x675

theorem grid : Lift.gate 238 14 26 frame split 144264
    (Carrier.stop 238 schedule gridRef16x675) = true := by decide +kernel

theorem entered : Lift.Entry rule 144264 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-24,54,63⟩ 237 26 144264
    (Carrier.stop 238 schedule gridRef16x675) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 144264 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 144264 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [14, 30, 46, 62, 78, 96, 97, 98, 99, 103, 104, 109, 112, 114, 115, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 133, 134, 135, 140, 142, 147, 148, 149, 150, 151, 154, 156, 159, 160, 161, 162, 165, 166, 167, 170, 172, 175, 179, 180, 182, 183, 184, 187, 188, 192, 194, 195, 198, 201, 202, 203, 204, 207, 209, 210, 212, 215, 217, 222, 223, 226, 230, 231, 233, 236]

theorem transferred : RawEntry witness split 144264 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 144264 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 144264 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=144264) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (144264+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=144264) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 144264 frame ∧
      Highway (fun i => orbit v (144264+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x675
