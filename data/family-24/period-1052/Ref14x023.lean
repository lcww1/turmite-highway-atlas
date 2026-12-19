import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x023 158 0xd00e00f01000000000000100200000000100200000100200300400000100200300400500600700000000000000000100200300400000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 2650
#last_grid gridRef14x023 runRef14x023

namespace Ref14x023
def rule := Lift.literal 157 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 127, 128, 129, 130, 131, 139, 144, 147, 148, 151, 152, 153]
def split : Second.Split 12 := ⟨0,1,10,9,9,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xd00e00f01000000000000100200000000100200000100200300400000100200300400500600700000000000000000100200300400000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 127, 128, 129, 130, 131, 139, 144, 147, 148, 151, 152, 153]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=157) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 127, 128, 129, 130, 131, 139, 144, 147, 148, 151, 152, 153]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 2650 (start 15) gridRef14x023 := runRef14x023

theorem grid : Lift.gate 158 13 15 frame split 23837
    (Carrier.stop 158 schedule gridRef14x023) = true := by decide +kernel

theorem entered : Lift.Entry rule 23837 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-13,25,30⟩ 157 15 23837
    (Carrier.stop 158 schedule gridRef14x023) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23837 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23837 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 153 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 127, 128, 129, 130, 131, 139, 144, 147, 148, 151, 152, 153]

theorem transferred : RawEntry witness split 23837 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23837 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23837 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23837) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23837+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23837) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23837 frame ∧
      Highway (fun i => orbit v (23837+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x023
