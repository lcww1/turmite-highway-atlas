import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x516 125 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00d00e00f00000000100000100000000100200300400000100200300400000000100200300000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1151
#last_grid gridRef13x516 runRef13x516

namespace Ref13x516
def rule := Lift.literal 124 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 84, 85, 90, 95, 96, 98, 100, 101, 117]
def split : Second.Split 11 := ⟨4,6,11,4,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00d00e00f00000000100000100000000100200300400000100200300400000000100200300000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 125 schedule :=
  Lift.checked (k:=124) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 84, 85, 90, 95, 96, 98, 100, 101, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=124) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 84, 85, 90, 95, 96, 98, 100, 101, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 125 schedule 1151 (start 11) gridRef13x516 := runRef13x516

theorem grid : Lift.gate 125 13 11 frame split 13343
    (Carrier.stop 125 schedule gridRef13x516) = true := by decide +kernel

theorem entered : Lift.Entry rule 13343 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,21,24⟩ 124 11 13343
    (Carrier.stop 125 schedule gridRef13x516) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13343 ≤ 124 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13343 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 84, 85, 90, 95, 96, 98, 100, 101]

theorem transferred : RawEntry witness split 13343 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13343 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13343 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=13343) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13343+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=13343) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 124 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13343 frame ∧
      Highway (fun i => orbit v (13343+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=124) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x516
