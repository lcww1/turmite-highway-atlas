import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x285 158 0xc00d00e00f01001100000100200300400000000000100000000000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00000000000100200300000000100200300400000100000100000000100200300400000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 28 "" 16384 7045
#last_grid gridRef13x285 runRef13x285

namespace Ref13x285
def rule := Lift.literal 157 [11, 24, 37, 50, 63, 75, 76, 80, 85, 86, 88, 90, 95, 96, 100, 101, 102, 117, 130, 139, 140, 141, 142, 144, 145, 146, 151]
def split : Second.Split 11 := ⟨2,3,9,6,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,-5),.west⟩
def schedule := 0xc00d00e00f01001100000100200300400000000000100000000000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00000000000100200300000000100200300400000100000100000000100200300400000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 85, 86, 88, 90, 95, 96, 100, 101, 102, 117, 130, 139, 140, 141, 142, 144, 145, 146, 151]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=157) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 85, 86, 88, 90, 95, 96, 100, 101, 102, 117, 130, 139, 140, 141, 142, 144, 145, 146, 151]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 7045 (start 28) gridRef13x285 := runRef13x285

theorem grid : Lift.gate 158 34 28 frame split 73330
    (Carrier.stop 158 schedule gridRef13x285) = true := by decide +kernel

theorem entered : Lift.Entry rule 73330 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-26,46,44⟩ 157 28 73330
    (Carrier.stop 158 schedule gridRef13x285) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73330 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73330 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 151 [11, 24, 37, 50, 63, 75, 76, 80, 85, 86, 88, 90, 95, 96, 100, 101, 102, 117, 130, 139, 140, 141, 142, 144, 145, 146, 151]

theorem transferred : RawEntry witness split 73330 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73330 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73330 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=73330) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73330+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=73330) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73330 frame ∧
      Highway (fun i => orbit v (73330+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x285
