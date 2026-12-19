import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x182 165 0xd00e00000000100000100000000100000100200000100200300400500000000100000100000100200000100000000000100200300400500000100200300000000100200300400500600700000000000100000100000000100200300000000000000100200000000100200300400000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2081
#last_grid gridRef14x182 runRef14x182

namespace Ref14x182
def rule := Lift.literal 164 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 122, 123, 127, 133, 134, 135, 137, 140, 142, 144, 145, 151, 154, 156, 157, 159, 161, 162]
def split : Second.Split 12 := ⟨8,7,12,1,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00000000100000100000000100000100200000100200300400500000000100000100000100200000100000000000100200300400500000100200300000000100200300400500600700000000000100000100000000100200300000000000000100200000000100200300400000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 122, 123, 127, 133, 134, 135, 137, 140, 142, 144, 145, 151, 154, 156, 157, 159, 161, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=164) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 122, 123, 127, 133, 134, 135, 137, 140, 142, 144, 145, 151, 154, 156, 157, 159, 161, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 2081 (start 11) gridRef14x182 := runRef14x182

theorem grid : Lift.gate 165 13 11 frame split 21679
    (Carrier.stop 165 schedule gridRef14x182) = true := by decide +kernel

theorem entered : Lift.Entry rule 21679 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,26,26⟩ 164 11 21679
    (Carrier.stop 165 schedule gridRef14x182) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21679 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21679 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 122, 123, 127, 133, 134, 135, 137, 140, 142, 144, 145, 151, 154, 156, 157, 159, 161, 162]

theorem transferred : RawEntry witness split 21679 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21679 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21679 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21679) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21679+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=21679) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21679 frame ∧
      Highway (fun i => orbit v (21679+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x182
