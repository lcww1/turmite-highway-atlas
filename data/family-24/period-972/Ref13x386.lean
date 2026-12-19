import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x386 214 0xc00d00000000100000100200000100000100200000100000000100200300400500600700000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100200000100000100200000100000000100200300400500600700000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 4646
#last_grid gridRef13x386 runRef13x386

namespace Ref13x386
def rule := Lift.literal 213 [11, 24, 37, 50, 63, 77, 78, 79, 80, 83, 91, 92, 94, 97, 99, 102, 104, 105, 117, 130, 143, 156, 169, 183, 184, 185, 186, 189, 197, 198, 200, 203, 205, 208, 210, 211]
def split : Second.Split 11 := ⟨3,2,2,5,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,12),.west⟩
def schedule := 0xc00d00000000100000100200000100000100200000100000000100200300400500600700000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100200000100000100200000100000000100200300400500600700000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[11, 24, 37, 50, 63, 77, 78, 79, 80, 83, 91, 92, 94, 97, 99, 102, 104, 105, 117, 130, 143, 156, 169, 183, 184, 185, 186, 189, 197, 198, 200, 203, 205, 208, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=213) (rs:=[11, 24, 37, 50, 63, 77, 78, 79, 80, 83, 91, 92, 94, 97, 99, 102, 104, 105, 117, 130, 143, 156, 169, 183, 184, 185, 186, 189, 197, 198, 200, 203, 205, 208, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 4646 (start 29) gridRef13x386 := runRef13x386

theorem grid : Lift.gate 214 22 29 frame split 49520
    (Carrier.stop 214 schedule gridRef13x386) = true := by decide +kernel

theorem entered : Lift.Entry rule 49520 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-14,43,37⟩ 213 29 49520
    (Carrier.stop 214 schedule gridRef13x386) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49520 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49520 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 77, 78, 79, 80, 83, 91, 92, 94, 97, 99, 102, 104, 105]

theorem transferred : RawEntry witness split 49520 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49520 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49520 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=49520) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49520+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=49520) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49520 frame ∧
      Highway (fun i => orbit v (49520+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x386
