import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x144 163 0xd00000000000100000100200300400500600700000100200300400500600700800000000100200000000000000000100200000000100200000000100000000100000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 2096
#last_grid gridRef14x144 runRef14x144

namespace Ref14x144
def rule := Lift.literal 162 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 128, 129, 132, 133, 134, 135, 136, 139, 140, 149, 157, 159, 160, 161]
def split : Second.Split 12 := ⟨1,0,1,8,10,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00000000000100000100200300400500600700000100200300400500600700800000000100200000000000000000100200000000100200000000100000000100000000000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 128, 129, 132, 133, 134, 135, 136, 139, 140, 149, 157, 159, 160, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=162) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 128, 129, 132, 133, 134, 135, 136, 139, 140, 149, 157, 159, 160, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 2096 (start 12) gridRef14x144 := runRef14x144

theorem grid : Lift.gate 163 13 12 frame split 23901
    (Carrier.stop 163 schedule gridRef14x144) = true := by decide +kernel

theorem entered : Lift.Entry rule 23901 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-21,24,31⟩ 162 12 23901
    (Carrier.stop 163 schedule gridRef14x144) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23901 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23901 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [12, 26, 40, 54, 68, 81, 82, 83, 88, 89, 96, 98, 102, 104, 109, 110, 114, 117, 118, 119, 121, 122, 124, 125, 128, 129, 132, 133, 134, 135, 136, 139, 140, 149, 157, 159, 160, 161]

theorem transferred : RawEntry witness split 23901 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23901 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23901 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23901) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23901+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23901) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23901 frame ∧
      Highway (fun i => orbit v (23901+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x144
