import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x110 243 0xf00000100000000000100200300400500000100000100200000100000100200000100200000000000100000000000000000000000000100000000000000000000100000100000100200300400000100000100000100000100200000100000000000000000100000100200300000100000000000100000000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 28 "" 16384 15953
#last_grid gridRef16x110 runRef16x110

namespace Ref16x110
def rule := Lift.literal 242 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 166, 167, 168, 170, 174, 176, 177, 178, 179, 180, 182, 185, 187, 189, 191, 196, 198, 200, 201, 202, 203, 204, 205, 207, 208, 209, 210, 211, 212, 213, 214, 216, 217, 218, 221, 224, 226, 229, 231, 237, 238, 239, 241]
def split : Second.Split 14 := ⟨0,7,5,11,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0xf00000100000000000100200300400500000100000100200000100000100200000100200000000000100000000000000000000000000100000000000000000000100000100000100200300400000100000100000100000100200000100000000000000000100000100200300000100000000000100000000100200300400000000000000000000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 166, 167, 168, 170, 174, 176, 177, 178, 179, 180, 182, 185, 187, 189, 191, 196, 198, 200, 201, 202, 203, 204, 205, 207, 208, 209, 210, 211, 212, 213, 214, 216, 217, 218, 221, 224, 226, 229, 231, 237, 238, 239, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 166, 167, 168, 170, 174, 176, 177, 178, 179, 180, 182, 185, 187, 189, 191, 196, 198, 200, 201, 202, 203, 204, 205, 207, 208, 209, 210, 211, 212, 213, 214, 216, 217, 218, 221, 224, 226, 229, 231, 237, 238, 239, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 15953 (start 28) gridRef16x110 := runRef16x110

theorem grid : Lift.gate 243 52 28 frame split 126556
    (Carrier.stop 243 schedule gridRef16x110) = true := by decide +kernel

theorem entered : Lift.Entry rule 126556 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-38,55,64⟩ 242 28 126556
    (Carrier.stop 243 schedule gridRef16x110) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 126556 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 126556 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 154, 155, 156, 157, 158, 163, 164, 166, 167, 168, 170, 174, 176, 177, 178, 179, 180, 182, 185, 187, 189, 191, 196, 198, 200, 201, 202, 203, 204, 205, 207, 208, 209, 210, 211, 212, 213, 214, 216, 217, 218, 221, 224, 226, 229, 231, 237, 238, 239, 241]

theorem transferred : RawEntry witness split 126556 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 126556 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 126556 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=126556) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (126556+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=126556) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 126556 frame ∧
      Highway (fun i => orbit v (126556+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x110
