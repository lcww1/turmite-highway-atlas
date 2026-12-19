import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x317 183 0xd00000100000000100200000100200300000100000000000100000000000100000100000100200300400500600700000000000000100200300000100200000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 3235
#last_grid gridRef14x317 runRef14x317

namespace Ref14x317
def rule := Lift.literal 182 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 144, 148, 149, 150, 151, 159, 161, 163, 164, 165, 167, 168, 169, 171, 175, 178, 179, 181]
def split : Second.Split 12 := ⟨7,8,7,2,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000100000000100200000100200300000100000000000100000000000100000100000100200300400500600700000000000000100200300000100200000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 144, 148, 149, 150, 151, 159, 161, 163, 164, 165, 167, 168, 169, 171, 175, 178, 179, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=182) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 144, 148, 149, 150, 151, 159, 161, 163, 164, 165, 167, 168, 169, 171, 175, 178, 179, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 3235 (start 12) gridRef14x317 := runRef14x317

theorem grid : Lift.gate 183 13 12 frame split 26167
    (Carrier.stop 183 schedule gridRef14x317) = true := by decide +kernel

theorem entered : Lift.Entry rule 26167 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,25,28⟩ 182 12 26167
    (Carrier.stop 183 schedule gridRef14x317) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26167 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26167 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 144, 148, 149, 150, 151, 159, 161, 163, 164, 165, 167, 168, 169, 171, 175, 178, 179, 181]

theorem transferred : RawEntry witness split 26167 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26167 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26167 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=26167) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26167+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=26167) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26167 frame ∧
      Highway (fun i => orbit v (26167+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x317
