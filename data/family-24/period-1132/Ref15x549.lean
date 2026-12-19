import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x549 229 0xe00f01001101201301401501601701801901a00000000100000000000000000100200000100200300000000100200000100200300000100200000100200300400000100200000100000100000000100000100000100200000000100000000100000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 30 "" 16384 10565
#last_grid gridRef15x549 runRef15x549

namespace Ref15x549
def rule := Lift.literal 228 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 180, 182, 185, 190, 193, 197, 200, 201, 205, 208, 209, 210, 211, 212, 214, 215]
def split : Second.Split 13 := ⟨7,8,10,3,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f01001101201301401501601701801901a00000000100000000000000000100200000100200300000000100200000100200300000100200000100200300400000100200000100000100000000100000100000100200000000100000000100000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 180, 182, 185, 190, 193, 197, 200, 201, 205, 208, 209, 210, 211, 212, 214, 215]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=228) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 180, 182, 185, 190, 193, 197, 200, 201, 205, 208, 209, 210, 211, 212, 214, 215]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 10565 (start 30) gridRef15x549 := runRef15x549

theorem grid : Lift.gate 229 13 30 frame split 80579
    (Carrier.stop 229 schedule gridRef15x549) = true := by decide +kernel

theorem entered : Lift.Entry rule 80579 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-14,47,38⟩ 228 30 80579
    (Carrier.stop 229 schedule gridRef15x549) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80579 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80579 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 215 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 166, 167, 169, 170, 173, 175, 177, 178, 180, 182, 185, 190, 193, 197, 200, 201, 205, 208, 209, 210, 211, 212, 214, 215]

theorem transferred : RawEntry witness split 80579 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80579 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80579 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=80579) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80579+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=80579) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80579 frame ∧
      Highway (fun i => orbit v (80579+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x549
