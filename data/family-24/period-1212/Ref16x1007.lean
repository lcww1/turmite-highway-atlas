import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1007 218 0xf01000000000100200000000000000000100000000100200000000000100000100200000100000100200000100200300000100000100200300000000000000100000000000100200000000100200000100000000100200000000000100000100000100000100000100200300400500000100200300000000000100200000100200000100200000100200300400000000100200000100000000100200300000000100200300000100200300000100200300000100000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 15575
#last_grid gridRef16x1007 runRef16x1007

namespace Ref16x1007
def rule := Lift.literal 217 [14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 189, 192, 194, 197, 199, 200, 201, 204, 205, 207, 208, 209, 210, 211, 214, 215]
def split : Second.Split 14 := ⟨5,2,2,6,10,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(28,16),.east⟩
def schedule := 0xf01000000000100200000000000000000100000000100200000000000100000100200000100000100200000100200300000100000100200300000000000000100000000000100200000000100200000100000000100200000000000100000100000100000100000100200300400500000100200300000000000100200000100200000100200000100200300400000000100200000100000000100200300000000100200300000100200300000100200300000100000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 189, 192, 194, 197, 199, 200, 201, 204, 205, 207, 208, 209, 210, 211, 214, 215]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=217) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 189, 192, 194, 197, 199, 200, 201, 204, 205, 207, 208, 209, 210, 211, 214, 215]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 15575 (start 24) gridRef16x1007 := runRef16x1007

theorem grid : Lift.gate 218 41 24 frame split 116988
    (Carrier.stop 218 schedule gridRef16x1007) = true := by decide +kernel

theorem entered : Lift.Entry rule 116988 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-13,50,44⟩ 217 24 116988
    (Carrier.stop 218 schedule gridRef16x1007) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 116988 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 116988 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 215 [14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 183, 185, 189, 192, 194, 197, 199, 200, 201, 204, 205, 207, 208, 209, 210, 211, 214, 215]

theorem transferred : RawEntry witness split 116988 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 116988 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 116988 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=116988) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (116988+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=116988) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 116988 frame ∧
      Highway (fun i => orbit v (116988+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1007
