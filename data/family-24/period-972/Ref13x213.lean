import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x213 202 0xc00d00e00000000100200000100200300000000000100200000100200300400000100000100000100200000000000100000000100000000000000000000100000000000100000000100200000000000100000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000000100200000000000000100000100200000100200300000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 6478
#last_grid gridRef13x213 runRef13x213

namespace Ref13x213
def rule := Lift.literal 201 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 146, 147, 149, 150, 151, 154, 155, 157, 158, 159, 161, 162, 163, 164, 165, 166, 168, 169, 171, 172, 173, 176, 178, 180, 185, 188, 189, 190, 194, 197, 198]
def split : Second.Split 11 := ⟨1,7,9,7,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xc00d00e00000000100200000100200300000000000100200000100200300400000100000100000100200000000000100000000100000000000000000000100000000000100000000100200000000000100000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000000100200000000000000100000100200000100200300000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 146, 147, 149, 150, 151, 154, 155, 157, 158, 159, 161, 162, 163, 164, 165, 166, 168, 169, 171, 172, 173, 176, 178, 180, 185, 188, 189, 190, 194, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=201) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 146, 147, 149, 150, 151, 154, 155, 157, 158, 159, 161, 162, 163, 164, 165, 166, 168, 169, 171, 172, 173, 176, 178, 180, 185, 188, 189, 190, 194, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 6478 (start 21) gridRef13x213 := runRef13x213

theorem grid : Lift.gate 202 22 21 frame split 54441
    (Carrier.stop 202 schedule gridRef13x213) = true := by decide +kernel

theorem entered : Lift.Entry rule 54441 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-22,36,49⟩ 201 21 54441
    (Carrier.stop 202 schedule gridRef13x213) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54441 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54441 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 146, 147, 149, 150, 151, 154, 155, 157, 158, 159, 161, 162, 163, 164, 165, 166, 168, 169, 171, 172, 173, 176, 178, 180, 185, 188, 189, 190, 194, 197, 198]

theorem transferred : RawEntry witness split 54441 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54441 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54441 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54441) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54441+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=54441) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 201 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54441 frame ∧
      Highway (fun i => orbit v (54441+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=201) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x213
