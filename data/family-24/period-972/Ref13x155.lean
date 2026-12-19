import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x155 175 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000000000000000100000100200000000100200000000000100200000000000000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 3301
#last_grid gridRef13x155 runRef13x155

namespace Ref13x155
def rule := Lift.literal 174 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 90, 91, 94, 96, 97, 98, 99, 100, 101, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨7,7,0,1,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,14),.north⟩
def schedule := 0xc00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000000000000000100000100200000000100200000000000100200000000000000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 90, 91, 94, 96, 97, 98, 99, 100, 101, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=174) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 90, 91, 94, 96, 97, 98, 99, 100, 101, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 3301 (start 11) gridRef13x155 := runRef13x155

theorem grid : Lift.gate 175 13 11 frame split 31025
    (Carrier.stop 175 schedule gridRef13x155) = true := by decide +kernel

theorem entered : Lift.Entry rule 31025 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,34,29⟩ 174 11 31025
    (Carrier.stop 175 schedule gridRef13x155) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31025 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31025 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 90, 91, 94, 96, 97, 98, 99, 100, 101]

theorem transferred : RawEntry witness split 31025 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31025 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31025 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=31025) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31025+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=31025) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31025 frame ∧
      Highway (fun i => orbit v (31025+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x155
