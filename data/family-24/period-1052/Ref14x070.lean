import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x070 216 0xd00e00f01000000000000100000000100200000000100200300400500600000000000100000000000000100200000100000100200300000100200300400000100200300000000100200300000100000000000100000000100200000000100000100200300400000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 7291
#last_grid gridRef14x070 runRef14x070

namespace Ref14x070
def rule := Lift.literal 215 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 152, 154, 155, 158, 159, 161, 162, 163, 165, 169, 170, 174, 179, 183, 185, 188, 189, 190, 191, 193, 194, 195, 202, 203, 206, 207, 209, 210, 211]
def split : Second.Split 12 := ⟨9,5,7,0,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00f01000000000000100000000100200000000100200300400500600000000000100000000000000100200000100000100200300000100200300400000100200300000000100200300000100000000000100000000100200000000100000100200300400000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 152, 154, 155, 158, 159, 161, 162, 163, 165, 169, 170, 174, 179, 183, 185, 188, 189, 190, 191, 193, 194, 195, 202, 203, 206, 207, 209, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=215) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 152, 154, 155, 158, 159, 161, 162, 163, 165, 169, 170, 174, 179, 183, 185, 188, 189, 190, 191, 193, 194, 195, 202, 203, 206, 207, 209, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 7291 (start 21) gridRef14x070 := runRef14x070

theorem grid : Lift.gate 216 13 21 frame split 57807
    (Carrier.stop 216 schedule gridRef14x070) = true := by decide +kernel

theorem entered : Lift.Entry rule 57807 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,43,33⟩ 215 21 57807
    (Carrier.stop 216 schedule gridRef14x070) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57807 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57807 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 152, 154, 155, 158, 159, 161, 162, 163, 165, 169, 170, 174, 179, 183, 185, 188, 189, 190, 191, 193, 194, 195, 202, 203, 206, 207, 209, 210, 211]

theorem transferred : RawEntry witness split 57807 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57807 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57807 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=57807) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57807+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=57807) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57807 frame ∧
      Highway (fun i => orbit v (57807+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x070
