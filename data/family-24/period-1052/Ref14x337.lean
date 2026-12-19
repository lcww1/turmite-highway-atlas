import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x337 165 0xd00000000000100200000100000100200000100000000000000000000000000000100200300400000000100000000100000100200000100000100200300000000100200300400500600000100000100200300400500000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 2713
#last_grid gridRef14x337 runRef14x337

namespace Ref14x337
def rule := Lift.literal 164 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 143, 144, 145, 146, 147, 148, 149, 150, 151, 153, 156, 158, 161, 162, 163]
def split : Second.Split 12 := ⟨2,3,12,7,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000000000100200000100000100200000100000000000000000000000000000100200300400000000100000000100000100200000100000100200300000000100200300400500600000100000100200300400500000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 143, 144, 145, 146, 147, 148, 149, 150, 151, 153, 156, 158, 161, 162, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=164) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 143, 144, 145, 146, 147, 148, 149, 150, 151, 153, 156, 158, 161, 162, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 2713 (start 12) gridRef14x337 := runRef14x337

theorem grid : Lift.gate 165 13 12 frame split 29423
    (Carrier.stop 165 schedule gridRef14x337) = true := by decide +kernel

theorem entered : Lift.Entry rule 29423 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,28,31⟩ 164 12 29423
    (Carrier.stop 165 schedule gridRef14x337) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29423 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29423 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 113, 115, 122, 123, 127, 129, 132, 134, 135, 137, 138, 143, 144, 145, 146, 147, 148, 149, 150, 151, 153, 156, 158, 161, 162, 163]

theorem transferred : RawEntry witness split 29423 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29423 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29423 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=29423) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29423+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=29423) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29423 frame ∧
      Highway (fun i => orbit v (29423+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x337
