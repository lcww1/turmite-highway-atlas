import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x932 163 0xf00000100000100000100200300000000000100000100200300000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 3309
#last_grid gridRef16x932 runRef16x932

namespace Ref16x932
def rule := Lift.literal 162 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 161]
def split : Second.Split 14 := ⟨4,10,2,7,2,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xf00000100000100000100200300000000000100000100200300000000100000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=162) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 3309 (start 20) gridRef16x932 := runRef16x932

theorem grid : Lift.gate 163 13 20 frame split 36039
    (Carrier.stop 163 schedule gridRef16x932) = true := by decide +kernel

theorem entered : Lift.Entry rule 36039 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-14,33,32⟩ 162 20 36039
    (Carrier.stop 163 schedule gridRef16x932) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36039 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36039 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 144, 145, 149, 151, 152, 153, 157, 159, 161]

theorem transferred : RawEntry witness split 36039 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36039 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36039 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=36039) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36039+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=36039) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36039 frame ∧
      Highway (fun i => orbit v (36039+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x932
