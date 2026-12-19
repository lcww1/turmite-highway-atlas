import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x045 211 0xc00000100200300000100000100000100200300400500000100200300400500000000100200000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000100200300000100000100000100200300400500000100200300400500000000100200000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 5116
#last_grid gridRef13x045 runRef13x045

namespace Ref13x045
def rule := Lift.literal 210 [11, 24, 37, 50, 63, 75, 76, 79, 82, 83, 89, 95, 97, 99, 103, 105, 117, 130, 143, 156, 169, 181, 182, 185, 188, 189, 195, 201, 203, 205, 209]
def split : Second.Split 11 := ⟨0,3,9,8,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xc00000100200300000100000100000100200300400500000100200300400500000000100200000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000100200300000100000100000100200300400500000100200300400500000000100200000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 82, 83, 89, 95, 97, 99, 103, 105, 117, 130, 143, 156, 169, 181, 182, 185, 188, 189, 195, 201, 203, 205, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=210) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 82, 83, 89, 95, 97, 99, 103, 105, 117, 130, 143, 156, 169, 181, 182, 185, 188, 189, 195, 201, 203, 205, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 5116 (start 23) gridRef13x045 := runRef13x045

theorem grid : Lift.gate 211 21 23 frame split 57837
    (Carrier.stop 211 schedule gridRef13x045) = true := by decide +kernel

theorem entered : Lift.Entry rule 57837 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-21,41,47⟩ 210 23 57837
    (Carrier.stop 211 schedule gridRef13x045) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57837 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57837 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 79, 82, 83, 89, 95, 97, 99, 103, 105]

theorem transferred : RawEntry witness split 57837 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57837 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57837 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=57837) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57837+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=57837) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57837 frame ∧
      Highway (fun i => orbit v (57837+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x045
