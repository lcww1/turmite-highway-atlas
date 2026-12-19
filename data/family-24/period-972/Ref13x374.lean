import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x374 193 0xc00000000000100200000100200300000100000100200300400000000100000100200000000100000100200000000000000000100000100200300400500600000000000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 2799
#last_grid gridRef13x374 runRef13x374

namespace Ref13x374
def rule := Lift.literal 192 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 148, 149, 150, 157, 159, 160, 161, 162, 163, 166, 168, 169, 172, 174, 175, 180, 182, 186, 189, 190, 191]
def split : Second.Split 11 := ⟨3,1,2,5,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xc00000000000100200000100200300000100000100200300400000000100000100200000000100000100200000000000000000100000100200300400500600000000000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 148, 149, 150, 157, 159, 160, 161, 162, 163, 166, 168, 169, 172, 174, 175, 180, 182, 186, 189, 190, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=192) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 148, 149, 150, 157, 159, 160, 161, 162, 163, 166, 168, 169, 172, 174, 175, 180, 182, 186, 189, 190, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 2799 (start 15) gridRef13x374 := runRef13x374

theorem grid : Lift.gate 193 13 15 frame split 27327
    (Carrier.stop 193 schedule gridRef13x374) = true := by decide +kernel

theorem entered : Lift.Entry rule 27327 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-14,26,30⟩ 192 15 27327
    (Carrier.stop 193 schedule gridRef13x374) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27327 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27327 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 148, 149, 150, 157, 159, 160, 161, 162, 163, 166, 168, 169, 172, 174, 175, 180, 182, 186, 189, 190, 191]

theorem transferred : RawEntry witness split 27327 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27327 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27327 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27327) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27327+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27327) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27327 frame ∧
      Highway (fun i => orbit v (27327+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x374
