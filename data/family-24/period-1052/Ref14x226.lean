import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x226 175 0xd00000100200300400500000000000100000000000100200000000000100200000000100000100000000100200000000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 13 "" 16384 2815
#last_grid gridRef14x226 runRef14x226

namespace Ref14x226
def rule := Lift.literal 174 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 147, 148, 150, 152, 153, 156, 157, 158, 161, 162, 163, 165, 166, 167, 173]
def split : Second.Split 12 := ⟨8,4,7,1,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000100200300400500000000000100000000000100200000000000100200000000100000100000000100200000000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 147, 148, 150, 152, 153, 156, 157, 158, 161, 162, 163, 165, 166, 167, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=174) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 147, 148, 150, 152, 153, 156, 157, 158, 161, 162, 163, 165, 166, 167, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 2815 (start 13) gridRef14x226 := runRef14x226

theorem grid : Lift.gate 175 13 13 frame split 22611
    (Carrier.stop 175 schedule gridRef14x226) = true := by decide +kernel

theorem entered : Lift.Entry rule 22611 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,24,25⟩ 174 13 22611
    (Carrier.stop 175 schedule gridRef14x226) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22611 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22611 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 173 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 147, 148, 150, 152, 153, 156, 157, 158, 161, 162, 163, 165, 166, 167, 173]

theorem transferred : RawEntry witness split 22611 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22611 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22611 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=22611) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22611+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=22611) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22611 frame ∧
      Highway (fun i => orbit v (22611+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x226
