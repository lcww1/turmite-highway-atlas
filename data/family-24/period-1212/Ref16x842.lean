import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x842 244 0xf00000000000100200000100000000100200000000000000100200000100200300000100000000100200300000000000000100200300000000000100200000000000000000000000000100200000100000100200300400000000000100200000000100200300000100200300000100200000100000100200000100200000000000100000100200000000000100000100200300000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 31 "" 16384 18315
#last_grid gridRef16x842 runRef16x842

namespace Ref16x842
def rule := Lift.literal 243 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 156, 158, 159, 160, 163, 166, 168, 171, 175, 179, 180, 183, 184, 185, 190, 192, 195, 196, 197, 198, 199, 200, 201, 202, 205, 206, 207, 211, 212, 213, 214, 218, 219, 221, 225, 228, 229, 230, 231, 234, 235, 237, 240, 241, 242]
def split : Second.Split 14 := ⟨4,4,2,7,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xf00000000000100200000100000000100200000000000000100200000100200300000100000000100200300000000000000100200300000000000100200000000000000000000000000100200000100000100200300400000000000100200000000100200300000100200300000100200000100000100200000100200000000000100000100200000000000100000100200300000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 156, 158, 159, 160, 163, 166, 168, 171, 175, 179, 180, 183, 184, 185, 190, 192, 195, 196, 197, 198, 199, 200, 201, 202, 205, 206, 207, 211, 212, 213, 214, 218, 219, 221, 225, 228, 229, 230, 231, 234, 235, 237, 240, 241, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=243) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 156, 158, 159, 160, 163, 166, 168, 171, 175, 179, 180, 183, 184, 185, 190, 192, 195, 196, 197, 198, 199, 200, 201, 202, 205, 206, 207, 211, 212, 213, 214, 218, 219, 221, 225, 228, 229, 230, 231, 234, 235, 237, 240, 241, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 18315 (start 31) gridRef16x842 := runRef16x842

theorem grid : Lift.gate 244 13 31 frame split 135055
    (Carrier.stop 244 schedule gridRef16x842) = true := by decide +kernel

theorem entered : Lift.Entry rule 135055 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-16,52,54⟩ 243 31 135055
    (Carrier.stop 244 schedule gridRef16x842) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 135055 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 135055 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 156, 158, 159, 160, 163, 166, 168, 171, 175, 179, 180, 183, 184, 185, 190, 192, 195, 196, 197, 198, 199, 200, 201, 202, 205, 206, 207, 211, 212, 213, 214, 218, 219, 221, 225, 228, 229, 230, 231, 234, 235, 237, 240, 241, 242]

theorem transferred : RawEntry witness split 135055 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 135055 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 135055 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=135055) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (135055+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=135055) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 135055 frame ∧
      Highway (fun i => orbit v (135055+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x842
