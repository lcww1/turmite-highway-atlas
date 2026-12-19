import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x273 184 0xc00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100000100200300400000000100200300400000100000000100000100200000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 26 "" 16384 7145
#last_grid gridRef13x273 runRef13x273

namespace Ref13x273
def rule := Lift.literal 183 [11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 84, 86, 87, 89, 94, 95, 100, 102, 104, 117, 130, 143, 156, 169, 182]
def split : Second.Split 11 := ⟨2,2,9,6,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,28),.north⟩
def schedule := 0xc00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100000100200300400000000100200300400000100000000100000100200000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 84, 86, 87, 89, 94, 95, 100, 102, 104, 117, 130, 143, 156, 169, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=183) (rs:=[11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 84, 86, 87, 89, 94, 95, 100, 102, 104, 117, 130, 143, 156, 169, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 7145 (start 26) gridRef13x273 := runRef13x273

theorem grid : Lift.gate 184 13 26 frame split 69417
    (Carrier.stop 184 schedule gridRef13x273) = true := by decide +kernel

theorem entered : Lift.Entry rule 69417 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-26,37,56⟩ 183 26 69417
    (Carrier.stop 184 schedule gridRef13x273) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69417 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69417 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 77, 79, 80, 81, 84, 86, 87, 89, 94, 95, 100, 102, 104]

theorem transferred : RawEntry witness split 69417 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69417 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69417 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=69417) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69417+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=69417) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69417 frame ∧
      Highway (fun i => orbit v (69417+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x273
