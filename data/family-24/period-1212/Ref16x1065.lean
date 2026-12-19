import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1065 244 0xf01001101201301400000000100000000100000100000100200300000000000000100200300400000100000100200000100000000100000100200000000000000100200000100200000000100000100200300000000100200000000000100000000100200300000100200000100000100200000000000100200000000000000100200000100000100200000000000000000100200300400000100000100200300400000000000100000000100200000000100000000100200000000000000100000000100000100200000100200300400000000100200300000000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 27 "" 16384 14283
#last_grid gridRef16x1065 runRef16x1065

namespace Ref16x1065
def rule := Lift.literal 243 [14, 30, 46, 62, 78, 96, 97, 98, 99, 103, 104, 109, 112, 114, 115, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 133, 134, 135, 140, 142, 147, 148, 149, 150, 151, 154, 156, 159, 160, 161, 162, 165, 166, 167, 170, 172, 175, 179, 180, 182, 183, 184, 187, 188, 192, 194, 195, 198, 201, 202, 203, 204, 207, 209, 210, 212, 215, 217, 222, 223, 224, 225, 229, 231, 233, 234, 236, 237]
def split : Second.Split 14 := ⟨6,6,14,5,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-22),.east⟩
def schedule := 0xf01001101201301400000000100000000100000100000100200300000000000000100200300400000100000100200000100000000100000100200000000000000100200000100200000000100000100200300000000100200000000000100000000100200300000100200000100000100200000000000100200000000000000100200000100000100200000000000000000100200300400000100000100200300400000000000100000000100200000000100000000100200000000000000100000000100000100200000100200300400000000100200300000000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[14, 30, 46, 62, 78, 96, 97, 98, 99, 103, 104, 109, 112, 114, 115, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 133, 134, 135, 140, 142, 147, 148, 149, 150, 151, 154, 156, 159, 160, 161, 162, 165, 166, 167, 170, 172, 175, 179, 180, 182, 183, 184, 187, 188, 192, 194, 195, 198, 201, 202, 203, 204, 207, 209, 210, 212, 215, 217, 222, 223, 224, 225, 229, 231, 233, 234, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=243) (rs:=[14, 30, 46, 62, 78, 96, 97, 98, 99, 103, 104, 109, 112, 114, 115, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 133, 134, 135, 140, 142, 147, 148, 149, 150, 151, 154, 156, 159, 160, 161, 162, 165, 166, 167, 170, 172, 175, 179, 180, 182, 183, 184, 187, 188, 192, 194, 195, 198, 201, 202, 203, 204, 207, 209, 210, 212, 215, 217, 222, 223, 224, 225, 229, 231, 233, 234, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 14283 (start 27) gridRef16x1065 := runRef16x1065

theorem grid : Lift.gate 244 14 27 frame split 139560
    (Carrier.stop 244 schedule gridRef16x1065) = true := by decide +kernel

theorem entered : Lift.Entry rule 139560 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-24,55,62⟩ 243 27 139560
    (Carrier.stop 244 schedule gridRef16x1065) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 139560 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 139560 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [14, 30, 46, 62, 78, 96, 97, 98, 99, 103, 104, 109, 112, 114, 115, 117, 118, 119, 120, 123, 124, 126, 127, 130, 131, 133, 134, 135, 140, 142, 147, 148, 149, 150, 151, 154, 156, 159, 160, 161, 162, 165, 166, 167, 170, 172, 175, 179, 180, 182, 183, 184, 187, 188, 192, 194, 195, 198, 201, 202, 203, 204, 207, 209, 210, 212, 215, 217, 222, 223, 224, 225, 229, 231, 233, 234, 236, 237]

theorem transferred : RawEntry witness split 139560 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 139560 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 139560 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=139560) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (139560+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=139560) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 139560 frame ∧
      Highway (fun i => orbit v (139560+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1065
