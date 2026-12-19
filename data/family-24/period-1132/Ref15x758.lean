import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x758 202 0xe00f01001101201301401501601700000000100200300400500000100200300000100200000100000100200300400000000000000000100200300000100200000100200000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 8129
#last_grid gridRef15x758 runRef15x758

namespace Ref15x758
def rule := Lift.literal 201 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 175, 177, 180, 184, 190, 191]
def split : Second.Split 13 := ⟨4,6,2,6,5,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00f01001101201301401501601700000000100200300400500000100200300000100200000100000100200300400000000000000000100200300000100200000100200000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 175, 177, 180, 184, 190, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=201) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 175, 177, 180, 184, 190, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 8129 (start 17) gridRef15x758 := runRef15x758

theorem grid : Lift.gate 202 21 17 frame split 68515
    (Carrier.stop 202 schedule gridRef15x758) = true := by decide +kernel

theorem entered : Lift.Entry rule 68515 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,36,44⟩ 201 17 68515
    (Carrier.stop 202 schedule gridRef15x758) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68515 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68515 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 169, 170, 175, 177, 180, 184, 190, 191]

theorem transferred : RawEntry witness split 68515 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68515 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68515 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=68515) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68515+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=68515) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 201 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68515 frame ∧
      Highway (fun i => orbit v (68515+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=201) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x758
