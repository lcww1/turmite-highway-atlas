import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x579 181 0xd00e00000100200000100000100000000100200300000000000000000000100000000000000100000000100000000100200000100000000100000100200000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 3702
#last_grid gridRef14x579 runRef14x579

namespace Ref14x579
def rule := Lift.literal 180 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 150, 151, 153, 154, 156, 157, 158, 159, 161, 162, 163, 164, 165, 166, 170, 171, 173, 175, 178]
def split : Second.Split 12 := ⟨5,10,5,4,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00e00000100200000100000100000000100200300000000000000000000100000000000000100000000100000000100200000100000000100000100200000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 150, 151, 153, 154, 156, 157, 158, 159, 161, 162, 163, 164, 165, 166, 170, 171, 173, 175, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=180) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 150, 151, 153, 154, 156, 157, 158, 159, 161, 162, 163, 164, 165, 166, 170, 171, 173, 175, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 3702 (start 11) gridRef14x579 := runRef14x579

theorem grid : Lift.gate 181 13 11 frame split 30721
    (Carrier.stop 181 schedule gridRef14x579) = true := by decide +kernel

theorem entered : Lift.Entry rule 30721 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,26,27⟩ 180 11 30721
    (Carrier.stop 181 schedule gridRef14x579) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30721 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30721 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 142, 144, 145, 147, 150, 151, 153, 154, 156, 157, 158, 159, 161, 162, 163, 164, 165, 166, 170, 171, 173, 175, 178]

theorem transferred : RawEntry witness split 30721 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30721 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30721 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=30721) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30721+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=30721) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30721 frame ∧
      Highway (fun i => orbit v (30721+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x579
