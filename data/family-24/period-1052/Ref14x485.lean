import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x485 238 0xd00000100200300400000000100200300000100000100200000100200000000100200000000100200300400500600700800000100000100000000000100000000100000100000100000000000000100000100000100000100000000000000100000100200000100200000100000100000000000100000100000100200300400000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 29 "" 16384 15312
#last_grid gridRef14x485 runRef14x485

namespace Ref14x485
def rule := Lift.literal 237 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 224, 226, 230, 231, 236]
def split : Second.Split 12 := ⟨3,4,4,6,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00000100200300400000000100200300000100000100200000100200000000100200000000100200300400500600700800000100000100000000000100000000100000100000100000000000000100000100000100000100000000000000100000100200000100200000100000100000000000100000100000100200300400000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 224, 226, 230, 231, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 224, 226, 230, 231, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 15312 (start 29) gridRef14x485 := runRef14x485

theorem grid : Lift.gate 238 15 29 frame split 112025
    (Carrier.stop 238 schedule gridRef14x485) = true := by decide +kernel

theorem entered : Lift.Entry rule 112025 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-23,56,46⟩ 237 29 112025
    (Carrier.stop 238 schedule gridRef14x485) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 112025 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 112025 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 195, 196, 198, 199, 200, 202, 204, 213, 214, 217, 218, 221, 224, 226, 230, 231, 236]

theorem transferred : RawEntry witness split 112025 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 112025 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 112025 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=112025) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (112025+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=112025) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 112025 frame ∧
      Highway (fun i => orbit v (112025+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x485
