import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x093 135 0xc00d00000000100000000100000100200000000100200000100000100200300400500600700800900a00b00000100000100000000100200000000100000000000100200300000100200300000000000100000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 2840
#last_grid gridRef13x093 runRef13x093

namespace Ref13x093
def rule := Lift.literal 134 [11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 119, 122, 123, 126, 128, 129, 131, 132]
def split : Second.Split 11 := ⟨0,7,9,8,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xc00d00000000100000000100000100200000000100200000100000100200300400500600700800900a00b00000100000100000000100200000000100000000000100200300000100200300000000000100000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 135 schedule :=
  Lift.checked (k:=134) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 119, 122, 123, 126, 128, 129, 131, 132]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=134) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 119, 122, 123, 126, 128, 129, 131, 132]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 135 schedule 2840 (start 17) gridRef13x093 := runRef13x093

theorem grid : Lift.gate 135 13 17 frame split 24401
    (Carrier.stop 135 schedule gridRef13x093) = true := by decide +kernel

theorem entered : Lift.Entry rule 24401 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-13,26,26⟩ 134 17 24401
    (Carrier.stop 135 schedule gridRef13x093) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24401 ≤ 134 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24401 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 132 [11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 119, 122, 123, 126, 128, 129, 131, 132]

theorem transferred : RawEntry witness split 24401 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24401 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24401 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=24401) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24401+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=24401) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 134 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24401 frame ∧
      Highway (fun i => orbit v (24401+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=134) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x093
