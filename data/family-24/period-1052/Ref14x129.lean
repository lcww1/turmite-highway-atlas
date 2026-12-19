import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x129 187 0xd00000000000100000000000000000000000100000100000000000100000000000100200300000100000000000100000000100000000100000100200300000000100000100200300400000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 2563
#last_grid gridRef14x129 runRef14x129

namespace Ref14x129
def rule := Lift.literal 186 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 142, 144, 145, 149, 151, 152, 154, 155, 157, 158, 159, 161, 165, 166, 167, 169, 170, 171, 173, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185]
def split : Second.Split 12 := ⟨0,9,12,9,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00000000000100000000000000000000000100000100000000000100000000000100200300000100000000000100000000100000000100000100200300000000100000100200300400000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000000100200000100000000100200300000100000000100200300400500600000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 142, 144, 145, 149, 151, 152, 154, 155, 157, 158, 159, 161, 165, 166, 167, 169, 170, 171, 173, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=186) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 142, 144, 145, 149, 151, 152, 154, 155, 157, 158, 159, 161, 165, 166, 167, 169, 170, 171, 173, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 2563 (start 12) gridRef14x129 := runRef14x129

theorem grid : Lift.gate 187 13 12 frame split 27363
    (Carrier.stop 187 schedule gridRef14x129) = true := by decide +kernel

theorem entered : Lift.Entry rule 27363 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,27,32⟩ 186 12 27363
    (Carrier.stop 187 schedule gridRef14x129) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27363 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27363 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 185 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 93, 94, 96, 100, 101, 103, 106, 107, 123, 136, 137, 142, 144, 145, 149, 151, 152, 154, 155, 157, 158, 159, 161, 165, 166, 167, 169, 170, 171, 173, 175, 176, 177, 178, 179, 180, 181, 183, 184, 185]

theorem transferred : RawEntry witness split 27363 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27363 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27363 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=27363) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27363+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=27363) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27363 frame ∧
      Highway (fun i => orbit v (27363+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x129
