import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x013 151 0xd00e00000000100000000100200000000100000100200000000000000000100200000100200000000000000100200300400500600700000000000100000100000000100200300000000000000100200000000100200300400000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2117
#last_grid gridRef14x013 runRef14x013

namespace Ref14x013
def rule := Lift.literal 150 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 122, 123, 124, 125, 128, 131, 132, 133, 134, 135, 138, 140, 141, 144, 145, 147, 148]
def split : Second.Split 12 := ⟨9,9,12,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00000000100000000100200000000100000100200000000000000000100200000100200000000000000100200300400500600700000000000100000100000000100200300000000000000100200000000100200300400000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 122, 123, 124, 125, 128, 131, 132, 133, 134, 135, 138, 140, 141, 144, 145, 147, 148]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=150) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 122, 123, 124, 125, 128, 131, 132, 133, 134, 135, 138, 140, 141, 144, 145, 147, 148]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 2117 (start 11) gridRef14x013 := runRef14x013

theorem grid : Lift.gate 151 13 11 frame split 22967
    (Carrier.stop 151 schedule gridRef14x013) = true := by decide +kernel

theorem entered : Lift.Entry rule 22967 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,26,26⟩ 150 11 22967
    (Carrier.stop 151 schedule gridRef14x013) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22967 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22967 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 148 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 122, 123, 124, 125, 128, 131, 132, 133, 134, 135, 138, 140, 141, 144, 145, 147, 148]

theorem transferred : RawEntry witness split 22967 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22967 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22967 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=22967) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22967+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=22967) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22967 frame ∧
      Highway (fun i => orbit v (22967+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x013
