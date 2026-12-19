import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x018 193 0xd00000100000100000100200300000100000000000100000000000100200000100200300000000000000000000100200000000000000000100200000100200300400500000100200300000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 13 "" 16384 4371
#last_grid gridRef14x018 runRef14x018

namespace Ref14x018
def rule := Lift.literal 192 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 153, 156, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 172, 175, 176, 177, 179, 180, 181, 183, 187, 189, 191]
def split : Second.Split 12 := ⟨9,9,7,0,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000100000100000100200300000100000000000100000000000100200000100200300000000000000000000100200000000000000000100200000100200300400500000100200300000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 153, 156, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 172, 175, 176, 177, 179, 180, 181, 183, 187, 189, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=192) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 153, 156, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 172, 175, 176, 177, 179, 180, 181, 183, 187, 189, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 4371 (start 13) gridRef14x018 := runRef14x018

theorem grid : Lift.gate 193 14 13 frame split 31227
    (Carrier.stop 193 schedule gridRef14x018) = true := by decide +kernel

theorem entered : Lift.Entry rule 31227 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-19,27,32⟩ 192 13 31227
    (Carrier.stop 193 schedule gridRef14x018) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31227 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31227 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 153, 156, 157, 158, 159, 160, 163, 164, 165, 166, 167, 168, 172, 175, 176, 177, 179, 180, 181, 183, 187, 189, 191]

theorem transferred : RawEntry witness split 31227 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31227 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31227 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31227) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31227+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31227) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31227 frame ∧
      Highway (fun i => orbit v (31227+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x018
