import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x161 234 0xf01000000100200300400500000000100000100000000000000100200000100200300000000100200000100000000100000000000100200300400000000000100000000000000000100200000100200000000000100000100000000000000000100000000000000100000100000000000000100000100000000000000100000000100200300400000000000100200000000000100200300400000100200300400500000000000000000000000100200000000000000100000000000000000100000000000000100000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 10432
#last_grid gridRef16x161 runRef16x161

namespace Ref16x161
def rule := Lift.literal 233 [14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 209, 210, 214, 217, 218, 219, 220, 222, 224, 225, 231]
def split : Second.Split 14 := ⟨0,10,11,11,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-21),.east⟩
def schedule := 0xf01000000100200300400500000000100000100000000000000100200000100200300000000100200000100000000100000000000100200300400000000000100000000000000000100200000100200000000000100000100000000000000000100000000000000100000100000000000000100000100000000000000100000000100200300400000000000100200000000000100200300400000100200300400500000000000000000000000100200000000000000100000000000000000100000000000000100000100200300400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 209, 210, 214, 217, 218, 219, 220, 222, 224, 225, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=233) (rs:=[14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 209, 210, 214, 217, 218, 219, 220, 222, 224, 225, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 10432 (start 20) gridRef16x161 := runRef16x161

theorem grid : Lift.gate 234 15 20 frame split 82662
    (Carrier.stop 234 schedule gridRef16x161) = true := by decide +kernel

theorem entered : Lift.Entry rule 82662 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-24,43,44⟩ 233 20 82662
    (Carrier.stop 234 schedule gridRef16x161) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82662 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82662 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [14, 30, 46, 62, 78, 95, 100, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 115, 116, 119, 120, 121, 122, 123, 124, 125, 131, 136, 137, 138, 141, 142, 143, 148, 149, 151, 152, 153, 154, 156, 158, 159, 160, 161, 163, 165, 166, 167, 168, 170, 171, 172, 173, 174, 176, 178, 179, 180, 183, 186, 187, 188, 189, 190, 192, 193, 194, 199, 200, 201, 203, 204, 206, 209, 210, 214, 217, 218, 219, 220, 222, 224, 225, 231]

theorem transferred : RawEntry witness split 82662 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82662 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82662 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=82662) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82662+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=82662) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82662 frame ∧
      Highway (fun i => orbit v (82662+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x161
