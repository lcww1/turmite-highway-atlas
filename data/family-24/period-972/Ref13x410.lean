import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x410 164 0xc00d00000000100200300400000100000000100000000000100200000100000100200300400500000100000100200000100200300400000100000000100200300400500600000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 14 "" 16384 2074
#last_grid gridRef13x410 runRef13x410

namespace Ref13x410
def rule := Lift.literal 163 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 124, 125, 127, 132, 135, 137, 143, 145, 148, 149, 150, 152, 153, 155, 160, 161]
def split : Second.Split 11 := ⟨5,5,9,3,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xc00d00000000100200300400000100000000100000000000100200000100000100200300400500000100000100200000100200300400000100000000100200300400500600000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 124, 125, 127, 132, 135, 137, 143, 145, 148, 149, 150, 152, 153, 155, 160, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=163) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 124, 125, 127, 132, 135, 137, 143, 145, 148, 149, 150, 152, 153, 155, 160, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 2074 (start 14) gridRef13x410 := runRef13x410

theorem grid : Lift.gate 164 13 14 frame split 21393
    (Carrier.stop 164 schedule gridRef13x410) = true := by decide +kernel

theorem entered : Lift.Entry rule 21393 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,22,29⟩ 163 14 21393
    (Carrier.stop 164 schedule gridRef13x410) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21393 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21393 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 124, 125, 127, 132, 135, 137, 143, 145, 148, 149, 150, 152, 153, 155, 160, 161]

theorem transferred : RawEntry witness split 21393 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21393 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21393 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21393) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21393+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21393) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21393 frame ∧
      Highway (fun i => orbit v (21393+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x410
