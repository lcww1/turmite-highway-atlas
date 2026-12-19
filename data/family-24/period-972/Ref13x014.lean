import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x014 171 0xc00d00000100000000100000000100000100200300000100200000100200000000100000100000000100200300000100200300400500600000100200000100000100000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 3804
#last_grid gridRef13x014 runRef13x014

namespace Ref13x014
def rule := Lift.literal 170 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 128, 130, 133, 140, 144, 145, 147, 149, 150, 153, 156, 160, 162, 163, 165, 166, 168]
def split : Second.Split 11 := ⟨8,8,9,0,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00000100000000100000000100000100200300000100200000100200000000100000100000000100200300000100200300400500600000100200000100000100000100200300400500600700800000100200300400500600700800900a00b00000100200000000000000100000100200300400500600700000100200300400000000000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 128, 130, 133, 140, 144, 145, 147, 149, 150, 153, 156, 160, 162, 163, 165, 166, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=170) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 128, 130, 133, 140, 144, 145, 147, 149, 150, 153, 156, 160, 162, 163, 165, 166, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 3804 (start 12) gridRef13x014 := runRef13x014

theorem grid : Lift.gate 171 13 12 frame split 37149
    (Carrier.stop 171 schedule gridRef13x014) = true := by decide +kernel

theorem entered : Lift.Entry rule 37149 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-19,31,37⟩ 170 12 37149
    (Carrier.stop 171 schedule gridRef13x014) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37149 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37149 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 83, 84, 89, 97, 99, 100, 101, 102, 105, 117, 126, 128, 130, 133, 140, 144, 145, 147, 149, 150, 153, 156, 160, 162, 163, 165, 166, 168]

theorem transferred : RawEntry witness split 37149 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37149 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37149 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=37149) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37149+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=37149) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37149 frame ∧
      Highway (fun i => orbit v (37149+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x014
