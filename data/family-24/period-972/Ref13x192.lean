import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x192 183 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400000100200000000000000100200300000100200300000000100200300400000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 4742
#last_grid gridRef13x192 runRef13x192

namespace Ref13x192
def rule := Lift.literal 182 [11, 24, 37, 50, 63, 76, 79, 80, 85, 86, 90, 94, 95, 96, 97, 100, 105, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨7,3,11,1,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-19),.east⟩
def schedule := 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400000100200000000000000100200300000100200300000000100200300400000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[11, 24, 37, 50, 63, 76, 79, 80, 85, 86, 90, 94, 95, 96, 97, 100, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=182) (rs:=[11, 24, 37, 50, 63, 76, 79, 80, 85, 86, 90, 94, 95, 96, 97, 100, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 4742 (start 22) gridRef13x192 := runRef13x192

theorem grid : Lift.gate 183 14 22 frame split 50366
    (Carrier.stop 183 schedule gridRef13x192) = true := by decide +kernel

theorem entered : Lift.Entry rule 50366 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-21,35,46⟩ 182 22 50366
    (Carrier.stop 183 schedule gridRef13x192) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50366 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50366 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 79, 80, 85, 86, 90, 94, 95, 96, 97, 100, 105]

theorem transferred : RawEntry witness split 50366 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50366 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50366 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50366) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50366+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50366) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50366 frame ∧
      Highway (fun i => orbit v (50366+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x192
