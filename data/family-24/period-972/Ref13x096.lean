import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x096 183 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000100000000000100200000000000100200000100000100000000000000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 4526
#last_grid gridRef13x096 runRef13x096

namespace Ref13x096
def rule := Lift.literal 182 [11, 24, 37, 50, 63, 76, 77, 79, 80, 82, 83, 84, 85, 87, 89, 92, 93, 94, 97, 98, 99, 101, 105, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨0,8,0,8,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,3),.east⟩
def schedule := 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000100000000000100200000000000100200000100000100000000000000100000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 80, 82, 83, 84, 85, 87, 89, 92, 93, 94, 97, 98, 99, 101, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=182) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 80, 82, 83, 84, 85, 87, 89, 92, 93, 94, 97, 98, 99, 101, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 4526 (start 22) gridRef13x096 := runRef13x096

theorem grid : Lift.gate 183 32 22 frame split 43334
    (Carrier.stop 183 schedule gridRef13x096) = true := by decide +kernel

theorem entered : Lift.Entry rule 43334 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-17,39,37⟩ 182 22 43334
    (Carrier.stop 183 schedule gridRef13x096) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43334 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43334 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 77, 79, 80, 82, 83, 84, 85, 87, 89, 92, 93, 94, 97, 98, 99, 101, 105]

theorem transferred : RawEntry witness split 43334 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43334 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43334 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=43334) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43334+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=43334) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43334 frame ∧
      Highway (fun i => orbit v (43334+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x096
