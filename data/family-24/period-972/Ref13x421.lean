import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x421 163 0xc00000000000100000000000000100200000000000000100000100200300400500600000100000100200000100200300400000000000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 5272
#last_grid gridRef13x421 runRef13x421

namespace Ref13x421
def rule := Lift.literal 162 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 128, 129, 134, 137, 139, 146, 148, 149, 150, 151, 154, 155, 156, 157, 159, 160, 161]
def split : Second.Split 11 := ⟨3,5,1,5,4,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xc00000000000100000000000000100200000000000000100000100200300400500600000100000100200000100200300400000000000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 128, 129, 134, 137, 139, 146, 148, 149, 150, 151, 154, 155, 156, 157, 159, 160, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=162) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 128, 129, 134, 137, 139, 146, 148, 149, 150, 151, 154, 155, 156, 157, 159, 160, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 5272 (start 21) gridRef13x421 := runRef13x421

theorem grid : Lift.gate 163 22 21 frame split 51546
    (Carrier.stop 163 schedule gridRef13x421) = true := by decide +kernel

theorem entered : Lift.Entry rule 51546 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,40,35⟩ 162 21 51546
    (Carrier.stop 163 schedule gridRef13x421) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51546 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51546 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 128, 129, 134, 137, 139, 146, 148, 149, 150, 151, 154, 155, 156, 157, 159, 160, 161]

theorem transferred : RawEntry witness split 51546 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51546 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51546 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51546) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51546+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51546) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51546 frame ∧
      Highway (fun i => orbit v (51546+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x421
