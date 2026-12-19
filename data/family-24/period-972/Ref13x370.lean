import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x370 227 0xc00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200000100000100000100200300000000100000100200300000000000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000100200000100000100000100200300000000100000100200300000000000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 7382
#last_grid gridRef13x370 runRef13x370

namespace Ref13x370
def rule := Lift.literal 226 [11, 24, 37, 50, 63, 76, 80, 81, 82, 83, 87, 89, 90, 94, 96, 98, 101, 117, 130, 143, 156, 169, 182, 186, 187, 188, 189, 193, 195, 196, 200, 202, 204, 207, 223]
def split : Second.Split 11 := ⟨3,0,10,5,9,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,22),.west⟩
def schedule := 0xc00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200000100000100000100200300000000100000100200300000000000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000100200000100000100000100200300000000100000100200300000000000000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[11, 24, 37, 50, 63, 76, 80, 81, 82, 83, 87, 89, 90, 94, 96, 98, 101, 117, 130, 143, 156, 169, 182, 186, 187, 188, 189, 193, 195, 196, 200, 202, 204, 207, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=226) (rs:=[11, 24, 37, 50, 63, 76, 80, 81, 82, 83, 87, 89, 90, 94, 96, 98, 101, 117, 130, 143, 156, 169, 182, 186, 187, 188, 189, 193, 195, 196, 200, 202, 204, 207, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 7382 (start 22) gridRef13x370 := runRef13x370

theorem grid : Lift.gate 227 15 22 frame split 69724
    (Carrier.stop 227 schedule gridRef13x370) = true := by decide +kernel

theorem entered : Lift.Entry rule 69724 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-18,41,44⟩ 226 22 69724
    (Carrier.stop 227 schedule gridRef13x370) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69724 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69724 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 80, 81, 82, 83, 87, 89, 90, 94, 96, 98, 101]

theorem transferred : RawEntry witness split 69724 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69724 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69724 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=69724) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69724+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=69724) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69724 frame ∧
      Highway (fun i => orbit v (69724+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x370
