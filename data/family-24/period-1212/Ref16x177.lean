import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x177 248 0xf00000000000100200300400000000000100200300000100200000000000100000100000000000100200000000000000100000000000100000100200000000000100000000000100000000100200300000100200300000000100000000000100200300000000100000000100200000100000100000100000100200000100200300400000000000100200000000000100200000100200000000000100000100200000100200000100000100200300400500000100000000100200300000100200300000000100000100200000000100200300400500000100000100000000000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 18 "" 16384 12428
#last_grid gridRef16x177 runRef16x177

namespace Ref16x177
def rule := Lift.literal 247 [14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 210, 212, 213, 214, 216, 217, 218, 219, 222, 223, 224, 226, 228, 229, 230, 233, 237, 238, 239, 244, 245, 246]
def split : Second.Split 14 := ⟨0,11,12,11,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xf00000000000100200300400000000000100200300000100200000000000100000100000000000100200000000000000100000000000100000100200000000000100000000000100000000100200300000100200300000000100000000000100200300000000100000000100200000100000100000100000100200000100200300400000000000100200000000000100200000100200000000000100000100200000100200000100000100200300400500000100000000100200300000100200300000000100000100200000000100200300400500000100000100000000000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 248 schedule :=
  Lift.checked (k:=247) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 210, 212, 213, 214, 216, 217, 218, 219, 222, 223, 224, 226, 228, 229, 230, 233, 237, 238, 239, 244, 245, 246]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=247) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 210, 212, 213, 214, 216, 217, 218, 219, 222, 223, 224, 226, 228, 229, 230, 233, 237, 238, 239, 244, 245, 246]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 248 schedule 12428 (start 18) gridRef16x177 := runRef16x177

theorem grid : Lift.gate 248 20 18 frame split 108037
    (Carrier.stop 248 schedule gridRef16x177) = true := by decide +kernel

theorem entered : Lift.Entry rule 108037 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-20,50,49⟩ 247 18 108037
    (Carrier.stop 248 schedule gridRef16x177) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 108037 ≤ 247 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 108037 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 246 [14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 210, 212, 213, 214, 216, 217, 218, 219, 222, 223, 224, 226, 228, 229, 230, 233, 237, 238, 239, 244, 245, 246]

theorem transferred : RawEntry witness split 108037 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 108037 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 108037 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=108037) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (108037+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=108037) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 247 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 108037 frame ∧
      Highway (fun i => orbit v (108037+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=247) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x177
