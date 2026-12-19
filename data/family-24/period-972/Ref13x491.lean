import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x491 215 0xc00d00e00f01000000000100200000000000100000100000100200000000000000100200300400500600000000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000000100200000000000100000100000100200000000000000100200300400500600000000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 9701
#last_grid gridRef13x491 runRef13x491

namespace Ref13x491
def rule := Lift.literal 214 [11, 24, 37, 50, 63, 75, 78, 79, 80, 87, 88, 89, 90, 93, 95, 97, 98, 99, 102, 103, 117, 130, 143, 156, 169, 181, 184, 185, 186, 193, 194, 195, 196, 199, 201, 203, 204, 205, 208, 209]
def split : Second.Split 11 := ⟨4,9,0,4,0,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,19),.west⟩
def schedule := 0xc00d00e00f01000000000100200000000000100000100000100200000000000000100200300400500600000000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000000100200000000000100000100000100200000000000000100200300400500600000000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[11, 24, 37, 50, 63, 75, 78, 79, 80, 87, 88, 89, 90, 93, 95, 97, 98, 99, 102, 103, 117, 130, 143, 156, 169, 181, 184, 185, 186, 193, 194, 195, 196, 199, 201, 203, 204, 205, 208, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=214) (rs:=[11, 24, 37, 50, 63, 75, 78, 79, 80, 87, 88, 89, 90, 93, 95, 97, 98, 99, 102, 103, 117, 130, 143, 156, 169, 181, 184, 185, 186, 193, 194, 195, 196, 199, 201, 203, 204, 205, 208, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 9701 (start 29) gridRef13x491 := runRef13x491

theorem grid : Lift.gate 215 19 29 frame split 81362
    (Carrier.stop 215 schedule gridRef13x491) = true := by decide +kernel

theorem entered : Lift.Entry rule 81362 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-17,48,44⟩ 214 29 81362
    (Carrier.stop 215 schedule gridRef13x491) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 81362 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 81362 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 78, 79, 80, 87, 88, 89, 90, 93, 95, 97, 98, 99, 102, 103]

theorem transferred : RawEntry witness split 81362 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 81362 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 81362 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=81362) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (81362+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=81362) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 81362 frame ∧
      Highway (fun i => orbit v (81362+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x491
