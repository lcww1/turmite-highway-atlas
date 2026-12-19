import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x541 229 0xf01000000000100000100200300400500000100000000100200300400500000000000100000100200000000000000100200000100200000100200000100200000000000100200300000000000100000000100200000100000000000000000000100000100200000000000000100000000100200300000000000000100200000100200000100000100200300000100200000100200000100200000100200300000100000000100200300400500000000100200000000100200000000100000000000100200000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 8764
#last_grid gridRef16x541 runRef16x541

namespace Ref16x541
def rule := Lift.literal 228 [14, 30, 46, 62, 78, 93, 94, 96, 97, 100, 101, 102, 104, 105, 108, 109, 112, 113, 119, 120, 122, 126, 129, 132, 135, 139, 141, 144, 147, 148, 149, 150, 154, 155, 157, 158, 159, 160, 163, 165, 166, 167, 168, 169, 170, 172, 175, 176, 178, 179, 180, 184, 185, 186, 189, 192, 195, 198, 199, 200, 201, 204, 206, 207, 208, 214, 215, 217, 223, 225, 226]
def split : Second.Split 14 := ⟨2,10,1,9,2,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-16),.south⟩
def schedule := 0xf01000000000100000100200300400500000100000000100200300400500000000000100000100200000000000000100200000100200000100200000100200000000000100200300000000000100000000100200000100000000000000000000100000100200000000000000100000000100200300000000000000100200000100200000100000100200300000100200000100200000100200000100200300000100000000100200300400500000000100200000000100200000000100000000000100200000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 100, 101, 102, 104, 105, 108, 109, 112, 113, 119, 120, 122, 126, 129, 132, 135, 139, 141, 144, 147, 148, 149, 150, 154, 155, 157, 158, 159, 160, 163, 165, 166, 167, 168, 169, 170, 172, 175, 176, 178, 179, 180, 184, 185, 186, 189, 192, 195, 198, 199, 200, 201, 204, 206, 207, 208, 214, 215, 217, 223, 225, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=228) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 100, 101, 102, 104, 105, 108, 109, 112, 113, 119, 120, 122, 126, 129, 132, 135, 139, 141, 144, 147, 148, 149, 150, 154, 155, 157, 158, 159, 160, 163, 165, 166, 167, 168, 169, 170, 172, 175, 176, 178, 179, 180, 184, 185, 186, 189, 192, 195, 198, 199, 200, 201, 204, 206, 207, 208, 214, 215, 217, 223, 225, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 8764 (start 20) gridRef16x541 := runRef16x541

theorem grid : Lift.gate 229 13 20 frame split 66161
    (Carrier.stop 229 schedule gridRef16x541) = true := by decide +kernel

theorem entered : Lift.Entry rule 66161 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-17,36,34⟩ 228 20 66161
    (Carrier.stop 229 schedule gridRef16x541) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66161 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66161 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [14, 30, 46, 62, 78, 93, 94, 96, 97, 100, 101, 102, 104, 105, 108, 109, 112, 113, 119, 120, 122, 126, 129, 132, 135, 139, 141, 144, 147, 148, 149, 150, 154, 155, 157, 158, 159, 160, 163, 165, 166, 167, 168, 169, 170, 172, 175, 176, 178, 179, 180, 184, 185, 186, 189, 192, 195, 198, 199, 200, 201, 204, 206, 207, 208, 214, 215, 217, 223, 225, 226]

theorem transferred : RawEntry witness split 66161 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66161 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66161 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=66161) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66161+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=66161) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66161 frame ∧
      Highway (fun i => orbit v (66161+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x541
