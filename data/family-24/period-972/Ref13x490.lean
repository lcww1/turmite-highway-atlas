import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x490 177 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200000100000100200000100200300000000100200000000100200000100000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 24 "" 16384 7417
#last_grid gridRef13x490 runRef13x490

namespace Ref13x490
def rule := Lift.literal 176 [11, 24, 37, 50, 63, 75, 77, 78, 79, 81, 84, 85, 88, 89, 93, 96, 98, 101, 102, 105, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨4,9,1,4,0,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,20),.north⟩
def schedule := 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200000100000100200000100200300000000100200000000100200000100000000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 79, 81, 84, 85, 88, 89, 93, 96, 98, 101, 102, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=176) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 79, 81, 84, 85, 88, 89, 93, 96, 98, 101, 102, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 7417 (start 24) gridRef13x490 := runRef13x490

theorem grid : Lift.gate 177 13 24 frame split 68541
    (Carrier.stop 177 schedule gridRef13x490) = true := by decide +kernel

theorem entered : Lift.Entry rule 68541 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-26,43,48⟩ 176 24 68541
    (Carrier.stop 177 schedule gridRef13x490) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68541 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68541 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 77, 78, 79, 81, 84, 85, 88, 89, 93, 96, 98, 101, 102, 105]

theorem transferred : RawEntry witness split 68541 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68541 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68541 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=68541) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68541+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=68541) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68541 frame ∧
      Highway (fun i => orbit v (68541+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x490
