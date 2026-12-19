import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x124 207 0xd00e00f01001100000000100000100000100000000000000100000000100200000000100000100200000100000000100000100000000100200000100200300000000100200000100000100000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 5823
#last_grid gridRef14x124 runRef14x124

namespace Ref14x124
def rule := Lift.literal 206 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 168, 171, 172, 174, 176, 177, 179, 182, 184, 185, 188, 189, 191, 192, 193, 194, 196, 198, 200, 201]
def split : Second.Split 12 := ⟨0,9,7,9,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00f01001100000000100000100000100000000000000100000000100200000000100000100200000100000000100000100000000100200000100200300000000100200000100000100000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 168, 171, 172, 174, 176, 177, 179, 182, 184, 185, 188, 189, 191, 192, 193, 194, 196, 198, 200, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=206) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 168, 171, 172, 174, 176, 177, 179, 182, 184, 185, 188, 189, 191, 192, 193, 194, 196, 198, 200, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 5823 (start 16) gridRef14x124 := runRef14x124

theorem grid : Lift.gate 207 13 16 frame split 44235
    (Carrier.stop 207 schedule gridRef14x124) = true := by decide +kernel

theorem entered : Lift.Entry rule 44235 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,34,33⟩ 206 16 44235
    (Carrier.stop 207 schedule gridRef14x124) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44235 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44235 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 168, 171, 172, 174, 176, 177, 179, 182, 184, 185, 188, 189, 191, 192, 193, 194, 196, 198, 200, 201]

theorem transferred : RawEntry witness split 44235 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44235 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44235 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44235) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44235+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44235) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44235 frame ∧
      Highway (fun i => orbit v (44235+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x124
