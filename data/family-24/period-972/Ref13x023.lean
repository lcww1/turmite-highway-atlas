import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x023 202 0xc00d00e00f01000000100000000100000100200000000100200300000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000000000100200300400500000100000000100000100200000000100200300000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 5515
#last_grid gridRef13x023 runRef13x023

namespace Ref13x023
def rule := Lift.literal 201 [11, 24, 37, 50, 63, 75, 77, 81, 82, 85, 87, 88, 90, 96, 97, 98, 99, 102, 103, 104, 105, 117, 130, 143, 156, 169, 181, 183, 187, 188, 191, 193, 194, 196]
def split : Second.Split 11 := ⟨0,1,11,8,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-16),.east⟩
def schedule := 0xc00d00e00f01000000100000000100000100200000000100200300000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000000000100200300400500000100000000100000100200000000100200300000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[11, 24, 37, 50, 63, 75, 77, 81, 82, 85, 87, 88, 90, 96, 97, 98, 99, 102, 103, 104, 105, 117, 130, 143, 156, 169, 181, 183, 187, 188, 191, 193, 194, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=201) (rs:=[11, 24, 37, 50, 63, 75, 77, 81, 82, 85, 87, 88, 90, 96, 97, 98, 99, 102, 103, 104, 105, 117, 130, 143, 156, 169, 181, 183, 187, 188, 191, 193, 194, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 5515 (start 21) gridRef13x023 := runRef13x023

theorem grid : Lift.gate 202 14 21 frame split 48416
    (Carrier.stop 202 schedule gridRef13x023) = true := by decide +kernel

theorem entered : Lift.Entry rule 48416 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,36,36⟩ 201 21 48416
    (Carrier.stop 202 schedule gridRef13x023) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48416 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48416 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 77, 81, 82, 85, 87, 88, 90, 96, 97, 98, 99, 102, 103, 104, 105]

theorem transferred : RawEntry witness split 48416 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48416 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48416 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48416) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48416+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48416) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 201 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48416 frame ∧
      Highway (fun i => orbit v (48416+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=201) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x023
