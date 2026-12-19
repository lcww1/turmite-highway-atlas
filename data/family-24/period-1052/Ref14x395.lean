import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x395 194 0xd00e00f01001100000100200300400000000100200000000100200300400000000000100200300400000000100200000000000100000000100000000000100000100000000100200300000000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 4313
#last_grid gridRef14x395 runRef14x395

namespace Ref14x395
def rule := Lift.literal 193 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 148, 149, 151, 153, 154, 155, 157, 158, 160, 161, 162, 165, 166, 171, 172, 173, 178, 179, 182, 183, 188]
def split : Second.Split 12 := ⟨7,2,7,2,8,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00f01001100000100200300400000000100200000000100200300400000000000100200300400000000100200000000000100000000100000000000100000100000000100200300000000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 148, 149, 151, 153, 154, 155, 157, 158, 160, 161, 162, 165, 166, 171, 172, 173, 178, 179, 182, 183, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=193) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 148, 149, 151, 153, 154, 155, 157, 158, 160, 161, 162, 165, 166, 171, 172, 173, 178, 179, 182, 183, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 4313 (start 11) gridRef14x395 := runRef14x395

theorem grid : Lift.gate 194 13 11 frame split 36163
    (Carrier.stop 194 schedule gridRef14x395) = true := by decide +kernel

theorem entered : Lift.Entry rule 36163 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,29,31⟩ 193 11 36163
    (Carrier.stop 194 schedule gridRef14x395) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36163 ≤ 193 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36163 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 148, 149, 151, 153, 154, 155, 157, 158, 160, 161, 162, 165, 166, 171, 172, 173, 178, 179, 182, 183, 188]

theorem transferred : RawEntry witness split 36163 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36163 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36163 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36163) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36163+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=36163) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 193 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36163 frame ∧
      Highway (fun i => orbit v (36163+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=193) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x395
