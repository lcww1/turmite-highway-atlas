import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder035 140 0xb00c00d00e00f01001100000100200300000100200000100000100200000100200300400500600700800900000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 1654
#last_grid gridOrder035 runOrder035

namespace Order035
def rule := Lift.literal 139 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 123, 125, 128, 132]
def split : Second.Split 10 := ⟨7,5,8,0,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xb00c00d00e00f01001100000100200300000100200000100000100200000100200300400500600700800900000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 140 schedule :=
  Lift.checked (k:=139) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 123, 125, 128, 132]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=139) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 123, 125, 128, 132]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 140 schedule 1654 (start 14) gridOrder035 := runOrder035

theorem grid : Lift.gate 140 13 14 frame split 16833
    (Carrier.stop 140 schedule gridOrder035) = true := by decide +kernel

theorem entered : Lift.Entry rule 16833 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,22,26⟩ 139 14 16833
    (Carrier.stop 140 schedule gridOrder035) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16833 ≤ 139 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16833 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 132 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 123, 125, 128, 132]

theorem transferred : RawEntry witness split 16833 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16833 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16833 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=16833) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16833+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=16833) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 139 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16833 frame ∧
      Highway (fun i => orbit v (16833+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=139) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order035
