import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x737 192 0xf00000100000000000000000100000000100200000000000000100200000000100000100000000100000100000100200000000100200000100000000000000100200000000000100200000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 6739
#last_grid gridRef16x737 runRef16x737

namespace Ref16x737
def rule := Lift.literal 191 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 145, 146, 147, 150, 151, 152, 153, 155, 158, 159, 162, 164, 166, 167, 169, 171, 172, 175, 176, 177, 178, 181, 182, 184, 185, 186, 187, 188, 190]
def split : Second.Split 14 := ⟨3,10,2,8,2,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xf00000100000000000000000100000000100200000000000000100200000000100000100000000100000100000100200000000100200000100000000000000100200000000000100200000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 145, 146, 147, 150, 151, 152, 153, 155, 158, 159, 162, 164, 166, 167, 169, 171, 172, 175, 176, 177, 178, 181, 182, 184, 185, 186, 187, 188, 190]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=191) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 145, 146, 147, 150, 151, 152, 153, 155, 158, 159, 162, 164, 166, 167, 169, 171, 172, 175, 176, 177, 178, 181, 182, 184, 185, 186, 187, 188, 190]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 6739 (start 22) gridRef16x737 := runRef16x737

theorem grid : Lift.gate 192 13 22 frame split 67879
    (Carrier.stop 192 schedule gridRef16x737) = true := by decide +kernel

theorem entered : Lift.Entry rule 67879 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-14,44,46⟩ 191 22 67879
    (Carrier.stop 192 schedule gridRef16x737) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67879 ≤ 191 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67879 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 190 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 145, 146, 147, 150, 151, 152, 153, 155, 158, 159, 162, 164, 166, 167, 169, 171, 172, 175, 176, 177, 178, 181, 182, 184, 185, 186, 187, 188, 190]

theorem transferred : RawEntry witness split 67879 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67879 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67879 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67879) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67879+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=67879) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 191 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67879 frame ∧
      Highway (fun i => orbit v (67879+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=191) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x737
