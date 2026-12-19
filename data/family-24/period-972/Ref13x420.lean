import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x420 139 0xc00d00e00f01001101201300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000100200300000100000100200300400500000100200300400500000000100200000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 2933
#last_grid gridRef13x420 runRef13x420

namespace Ref13x420
def rule := Lift.literal 138 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 82, 83, 89, 95, 97, 101, 117, 130]
def split : Second.Split 11 := ⟨5,4,11,3,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101201300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000100200300000100000100200300400500000100200300400500000000100200000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 139 schedule :=
  Lift.checked (k:=138) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 82, 83, 89, 95, 97, 101, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=138) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 82, 83, 89, 95, 97, 101, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 139 schedule 2933 (start 11) gridRef13x420 := runRef13x420

theorem grid : Lift.gate 139 13 11 frame split 32335
    (Carrier.stop 139 schedule gridRef13x420) = true := by decide +kernel

theorem entered : Lift.Entry rule 32335 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,30,34⟩ 138 11 32335
    (Carrier.stop 139 schedule gridRef13x420) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32335 ≤ 138 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32335 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 82, 83, 89, 95, 97, 101]

theorem transferred : RawEntry witness split 32335 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32335 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32335 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=32335) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32335+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=32335) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 138 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32335 frame ∧
      Highway (fun i => orbit v (32335+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=138) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x420
