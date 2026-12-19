import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x366 170 0xe00f00000100200000000000000000100200300000000100200300400500600700000100200300400000000100000100000100200000100200300000000100200300400500000100200000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 2996
#last_grid gridRef15x366 runRef15x366

namespace Ref15x366
def rule := Lift.literal 169 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 123, 129, 130, 134, 137, 139, 141, 142, 147, 155, 156, 160, 161, 162, 163, 164, 167]
def split : Second.Split 13 := ⟨8,9,11,2,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00f00000100200000000000000000100200300000000100200300400500600700000100200300400000000100000100000100200000100200300000000100200300400500000100200000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 123, 129, 130, 134, 137, 139, 141, 142, 147, 155, 156, 160, 161, 162, 163, 164, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=169) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 123, 129, 130, 134, 137, 139, 141, 142, 147, 155, 156, 160, 161, 162, 163, 164, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 2996 (start 23) gridRef15x366 := runRef15x366

theorem grid : Lift.gate 170 13 23 frame split 29945
    (Carrier.stop 170 schedule gridRef15x366) = true := by decide +kernel

theorem entered : Lift.Entry rule 29945 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-13,34,26⟩ 169 23 29945
    (Carrier.stop 170 schedule gridRef15x366) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29945 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29945 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 123, 129, 130, 134, 137, 139, 141, 142, 147, 155, 156, 160, 161, 162, 163, 164, 167]

theorem transferred : RawEntry witness split 29945 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29945 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29945 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29945) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29945+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29945) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29945 frame ∧
      Highway (fun i => orbit v (29945+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x366
