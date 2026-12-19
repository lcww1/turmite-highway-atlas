import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x012 144 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100000000000000100200000000000100200000000100200300400500000000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1709
#last_grid gridRef13x012 runRef13x012

namespace Ref13x012
def rule := Lift.literal 143 [11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 90, 93, 94, 95, 98, 99, 100, 101, 103, 104, 117, 130]
def split : Second.Split 11 := ⟨8,8,11,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100000000000000100200000000000100200000000100200300400500000000100200300400000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 144 schedule :=
  Lift.checked (k:=143) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 90, 93, 94, 95, 98, 99, 100, 101, 103, 104, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=143) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 90, 93, 94, 95, 98, 99, 100, 101, 103, 104, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 144 schedule 1709 (start 11) gridRef13x012 := runRef13x012

theorem grid : Lift.gate 144 13 11 frame split 17315
    (Carrier.stop 144 schedule gridRef13x012) = true := by decide +kernel

theorem entered : Lift.Entry rule 17315 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,24,24⟩ 143 11 17315
    (Carrier.stop 144 schedule gridRef13x012) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17315 ≤ 143 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17315 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 82, 83, 89, 90, 93, 94, 95, 98, 99, 100, 101, 103, 104]

theorem transferred : RawEntry witness split 17315 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17315 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17315 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17315) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17315+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17315) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 143 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17315 frame ∧
      Highway (fun i => orbit v (17315+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=143) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x012
