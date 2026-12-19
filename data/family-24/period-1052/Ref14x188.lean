import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x188 220 0xd00e00f01001101201301401501601701801901a01b01c00000100000000000000000000100200300400000100200300000100000100200300000100200000000100200300400500600700000100200300400000000100200300000000100000000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 6445
#last_grid gridRef14x188 runRef14x188

namespace Ref14x188
def rule := Lift.literal 219 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 181, 185, 187, 191, 196, 197, 198, 199, 200, 201, 203]
def split : Second.Split 12 := ⟨8,7,6,1,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00f01001101201301401501601701801901a01b01c00000100000000000000000000100200300400000100200300000100000100200300000100200000000100200300400500600700000100200300400000000100200300000000100000000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 181, 185, 187, 191, 196, 197, 198, 199, 200, 201, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=219) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 181, 185, 187, 191, 196, 197, 198, 199, 200, 201, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 6445 (start 20) gridRef14x188 := runRef14x188

theorem grid : Lift.gate 220 13 20 frame split 47839
    (Carrier.stop 220 schedule gridRef14x188) = true := by decide +kernel

theorem entered : Lift.Entry rule 47839 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-20,36,35⟩ 219 20 47839
    (Carrier.stop 220 schedule gridRef14x188) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47839 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47839 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 206 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 163, 164, 169, 177, 178, 181, 185, 187, 191, 196, 197, 198, 199, 200, 201, 203]

theorem transferred : RawEntry witness split 47839 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47839 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47839 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=47839) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47839+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=47839) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47839 frame ∧
      Highway (fun i => orbit v (47839+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x188
