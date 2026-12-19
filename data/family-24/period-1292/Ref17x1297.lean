import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1297 234 0x1001100000100000000000100200300000000000000000100200000100200300400000100200000100200300000100200300400000100000100200000100200300000000100000000100000000000100200300400500600700800000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 17289
#last_grid gridRef17x1297 runRef17x1297

namespace Ref17x1297
def rule := Lift.literal 233 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 182, 183, 184, 186, 187, 189, 190, 194, 197, 199, 204, 208, 211, 216, 219, 220, 221, 222, 223, 227, 228, 229, 231]
def split : Second.Split 15 := ⟨5,11,1,7,2,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-10),.east⟩
def schedule := 0x1001100000100000000000100200300000000000000000100200000100200300400000100200000100200300000100200300400000100000100200000100200300000000100000000100000000000100200300400500600700800000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 182, 183, 184, 186, 187, 189, 190, 194, 197, 199, 204, 208, 211, 216, 219, 220, 221, 222, 223, 227, 228, 229, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=233) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 182, 183, 184, 186, 187, 189, 190, 194, 197, 199, 204, 208, 211, 216, 219, 220, 221, 222, 223, 227, 228, 229, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 17289 (start 28) gridRef17x1297 := runRef17x1297

theorem grid : Lift.gate 234 20 28 frame split 108488
    (Carrier.stop 234 schedule gridRef17x1297) = true := by decide +kernel

theorem entered : Lift.Entry rule 108488 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-18,49,40⟩ 233 28 108488
    (Carrier.stop 234 schedule gridRef17x1297) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 108488 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 108488 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 182, 183, 184, 186, 187, 189, 190, 194, 197, 199, 204, 208, 211, 216, 219, 220, 221, 222, 223, 227, 228, 229, 231]

theorem transferred : RawEntry witness split 108488 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 108488 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 108488 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=108488) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (108488+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=108488) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 108488 frame ∧
      Highway (fun i => orbit v (108488+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1297
