import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x413 215 0xd00e00f00000000100200000100000100000000000000100000000100200000000000000100200000100000100000000100200300400000000100200000100200300000100000100000000100200000000100000000000100000000000000100200300000000100200300400500600700000000100200000000000000000100200000000000100000000100200300000000100200000000000000000000000100000100200000100000000100000100200000100000100000100200300000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 11844
#last_grid gridRef14x413 runRef14x413

namespace Ref14x413
def rule := Lift.literal 214 [12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 200, 201, 202, 203, 205, 207, 210, 211]
def split : Second.Split 12 := ⟨2,9,10,7,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,20),.west⟩
def schedule := 0xd00e00f00000000100200000100000100000000000000100000000100200000000000000100200000100000100000000100200300400000000100200000100200300000100000100000000100200000000100000000000100000000000000100200300000000100200300400500600700000000100200000000000000000100200000000000100000000100200300000000100200000000000000000000000100000100200000100000000100000100200000100000100000100200300000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 200, 201, 202, 203, 205, 207, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=214) (rs:=[12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 200, 201, 202, 203, 205, 207, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 11844 (start 28) gridRef14x413 := runRef14x413

theorem grid : Lift.gate 215 15 28 frame split 81296
    (Carrier.stop 215 schedule gridRef14x413) = true := by decide +kernel

theorem entered : Lift.Entry rule 81296 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-19,45,43⟩ 214 28 81296
    (Carrier.stop 215 schedule gridRef14x413) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 81296 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 81296 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 200, 201, 202, 203, 205, 207, 210, 211]

theorem transferred : RawEntry witness split 81296 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 81296 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 81296 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=81296) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (81296+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=81296) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 81296 frame ∧
      Highway (fun i => orbit v (81296+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x413
