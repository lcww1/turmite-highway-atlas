import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x033 181 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000100000100000000100200000100200300000000100000100000000100200000000100200000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 25 "" 16384 8702
#last_grid gridRef13x033 runRef13x033

namespace Ref13x033
def rule := Lift.literal 180 [11, 24, 37, 50, 63, 75, 76, 77, 78, 81, 82, 85, 86, 88, 90, 91, 95, 98, 99, 101, 103, 105, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨0,2,9,8,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-14),.south⟩
def schedule := 0xc00d00e00f01001101201301401501600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000100000100000000100200000100200300000000100000100000000100200000000100200000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 81, 82, 85, 86, 88, 90, 91, 95, 98, 99, 101, 103, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=180) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 81, 82, 85, 86, 88, 90, 91, 95, 98, 99, 101, 103, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 8702 (start 25) gridRef13x033 := runRef13x033

theorem grid : Lift.gate 181 15 25 frame split 75357
    (Carrier.stop 181 schedule gridRef13x033) = true := by decide +kernel

theorem entered : Lift.Entry rule 75357 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-17,42,49⟩ 180 25 75357
    (Carrier.stop 181 schedule gridRef13x033) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75357 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75357 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 81, 82, 85, 86, 88, 90, 91, 95, 98, 99, 101, 103, 105]

theorem transferred : RawEntry witness split 75357 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75357 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75357 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=75357) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75357+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=75357) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75357 frame ∧
      Highway (fun i => orbit v (75357+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x033
