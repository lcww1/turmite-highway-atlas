import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x167 158 0xe00000000000100200300000100000000000100200300400500600700000000100200000100200300400500600700000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 12 "" 16384 2649
#last_grid gridRef15x167 runRef15x167

namespace Ref15x167
def rule := Lift.literal 157 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 146, 147, 148, 150, 154, 155, 156]
def split : Second.Split 13 := ⟨0,11,13,10,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xe00000000000100200300000100000000000100200300400500600700000000100200000100200300400500600700000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 146, 147, 148, 150, 154, 155, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=157) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 146, 147, 148, 150, 154, 155, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 2649 (start 12) gridRef15x167 := runRef15x167

theorem grid : Lift.gate 158 13 12 frame split 33123
    (Carrier.stop 158 schedule gridRef15x167) = true := by decide +kernel

theorem entered : Lift.Entry rule 33123 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,28,32⟩ 157 12 33123
    (Carrier.stop 158 schedule gridRef15x167) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33123 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33123 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 134, 137, 138, 146, 147, 148, 150, 154, 155, 156]

theorem transferred : RawEntry witness split 33123 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33123 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33123 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=33123) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33123+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=33123) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33123 frame ∧
      Highway (fun i => orbit v (33123+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x167
