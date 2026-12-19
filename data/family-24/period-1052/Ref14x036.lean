import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x036 234 0xd00000000000100000000100200000100000100200000000000100000000000000100200300000100000100000000000000000000100200300000000000100200300000100200300400500600000000000000000100000100000000000000000000100200000000000100000100200000000000000100200300400500000000000100000000000000100200300000000100000000100000000100000100200300400500000000000000100000000100000000000000100200300400500000000100000000000000100200300400500000000000100200300400500600000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 11415
#last_grid gridRef14x036 runRef14x036

namespace Ref14x036
def rule := Lift.literal 233 [12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 199, 200, 201, 202, 203, 204, 206, 208, 212, 213, 214, 215, 217, 218, 219, 222, 224, 227, 228, 230, 231, 232]
def split : Second.Split 12 := ⟨0,2,10,9,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-21),.south⟩
def schedule := 0xd00000000000100000000100200000100000100200000000000100000000000000100200300000100000100000000000000000000100200300000000000100200300000100200300400500600000000000000000100000100000000000000000000100200000000000100000100200000000000000100200300400500000000000100000000000000100200300000000100000000100000000100000100200300400500000000000000100000000100000000000000100200300400500000000100000000000000100200300400500000000000100200300400500600000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 199, 200, 201, 202, 203, 204, 206, 208, 212, 213, 214, 215, 217, 218, 219, 222, 224, 227, 228, 230, 231, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=233) (rs:=[12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 199, 200, 201, 202, 203, 204, 206, 208, 212, 213, 214, 215, 217, 218, 219, 222, 224, 227, 228, 230, 231, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 11415 (start 24) gridRef14x036 := runRef14x036

theorem grid : Lift.gate 234 15 24 frame split 81351
    (Carrier.stop 234 schedule gridRef14x036) = true := by decide +kernel

theorem entered : Lift.Entry rule 81351 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-24,35,54⟩ 233 24 81351
    (Carrier.stop 234 schedule gridRef14x036) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 81351 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 81351 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 199, 200, 201, 202, 203, 204, 206, 208, 212, 213, 214, 215, 217, 218, 219, 222, 224, 227, 228, 230, 231, 232]

theorem transferred : RawEntry witness split 81351 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 81351 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 81351 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=81351) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (81351+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=81351) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 81351 frame ∧
      Highway (fun i => orbit v (81351+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x036
