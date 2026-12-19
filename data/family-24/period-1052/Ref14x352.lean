import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x352 194 0xd00000100200300000100200000100200300000000100200000000000000000000000000000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 18 "" 16384 3294
#last_grid gridRef14x352 runRef14x352

namespace Ref14x352
def rule := Lift.literal 193 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180, 181, 185, 188, 192]
def split : Second.Split 12 := ⟨7,5,11,2,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xd00000100200300000100200000100200300000000100200000000000000000000000000000100200300000100000100200000000000000000000100200300000000000000000100200000100000000000000100200000100200000100200000000100200000100200000100000100200300000000000100200300000100200300400500000100000100200300000100200300400500000000100200000000100200300000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180, 181, 185, 188, 192]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=193) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180, 181, 185, 188, 192]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 3294 (start 18) gridRef14x352 := runRef14x352

theorem grid : Lift.gate 194 20 18 frame split 36166
    (Carrier.stop 194 schedule gridRef14x352) = true := by decide +kernel

theorem entered : Lift.Entry rule 36166 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-13,37,29⟩ 193 18 36166
    (Carrier.stop 194 schedule gridRef14x352) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36166 ≤ 193 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36166 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 192 [12, 26, 40, 54, 68, 81, 82, 84, 88, 89, 92, 93, 99, 103, 105, 111, 115, 116, 117, 121, 123, 126, 129, 130, 133, 136, 139, 140, 141, 142, 144, 147, 148, 149, 150, 151, 155, 156, 157, 158, 159, 160, 163, 165, 169, 170, 171, 172, 173, 174, 175, 176, 177, 180, 181, 185, 188, 192]

theorem transferred : RawEntry witness split 36166 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36166 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36166 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36166) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36166+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36166) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 193 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36166 frame ∧
      Highway (fun i => orbit v (36166+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=193) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x352
