import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x254 225 0xd00e00f01000000000100000100200300400500600700000100000100000000000000100000100000100200300400000100000100000000000000100000100000100000100000000000000100000100200000100200000100000100000000000100000100000100200300400000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 9063
#last_grid gridRef14x254 runRef14x254

namespace Ref14x254
def rule := Lift.literal 224 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 198, 200, 202, 203, 204, 205, 207, 209, 217, 219, 220]
def split : Second.Split 12 := ⟨1,8,7,8,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00f01000000000100000100200300400500600700000100000100000000000000100000100000100200300400000100000100000000000000100000100000100000100000000000000100000100200000100200000100000100000000000100000100000100200300400000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 198, 200, 202, 203, 204, 205, 207, 209, 217, 219, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=224) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 198, 200, 202, 203, 204, 205, 207, 209, 217, 219, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 9063 (start 23) gridRef14x254 := runRef14x254

theorem grid : Lift.gate 225 13 23 frame split 67227
    (Carrier.stop 225 schedule gridRef14x254) = true := by decide +kernel

theorem entered : Lift.Entry rule 67227 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-20,47,37⟩ 224 23 67227
    (Carrier.stop 225 schedule gridRef14x254) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67227 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67227 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 157, 159, 161, 162, 163, 165, 167, 170, 173, 175, 176, 177, 178, 180, 182, 184, 186, 187, 188, 189, 191, 193, 198, 200, 202, 203, 204, 205, 207, 209, 217, 219, 220]

theorem transferred : RawEntry witness split 67227 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67227 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67227 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=67227) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67227+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=67227) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67227 frame ∧
      Highway (fun i => orbit v (67227+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x254
