import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x178 251 0xd00e00f01001101201301401501601701801901a01b00000000000000100000100200300400500000100000000000100000100000000000000000100200300400500600000000000000100200300400500000100000000100000000100200000000000100200300000100200300000000100200000000000100200000100000100200000000100000100200000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 24 "" 16384 13837
#last_grid gridRef14x178 runRef14x178

namespace Ref14x178
def rule := Lift.literal 250 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 202, 203, 204, 205, 212, 213, 214, 215, 216, 218, 220, 221, 222, 224, 230, 232, 233, 234, 235]
def split : Second.Split 12 := ⟨8,8,3,1,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00f01001101201301401501601701801901a01b00000000000000100000100200300400500000100000000000100000100000000000000000100200300400500600000000000000100200300400500000100000000100000000100200000000000100200300000100200300000000100200000000000100200000100000100200000000100000100200000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 251 schedule :=
  Lift.checked (k:=250) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 202, 203, 204, 205, 212, 213, 214, 215, 216, 218, 220, 221, 222, 224, 230, 232, 233, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=250) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 202, 203, 204, 205, 212, 213, 214, 215, 216, 218, 220, 221, 222, 224, 230, 232, 233, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 251 schedule 13837 (start 24) gridRef14x178 := runRef14x178

theorem grid : Lift.gate 251 13 24 frame split 86979
    (Carrier.stop 251 schedule gridRef14x178) = true := by decide +kernel

theorem entered : Lift.Entry rule 86979 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-20,42,45⟩ 250 24 86979
    (Carrier.stop 251 schedule gridRef14x178) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86979 ≤ 250 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86979 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 202, 203, 204, 205, 212, 213, 214, 215, 216, 218, 220, 221, 222, 224, 230, 232, 233, 234, 235]

theorem transferred : RawEntry witness split 86979 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86979 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86979 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=86979) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86979+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=86979) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 250 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86979 frame ∧
      Highway (fun i => orbit v (86979+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=250) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x178
