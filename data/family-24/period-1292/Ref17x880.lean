import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x880 186 0x1001101201301401500000000000100200300000100200000000100200000100000100000100200300000000100000000000000100200300000000000000100200300400000000100200000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 3967
#last_grid gridRef17x880 runRef17x880

namespace Ref17x880
def rule := Lift.literal 185 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 139, 140, 145, 146, 147, 148, 152, 153, 154, 155, 157, 158, 162, 164, 166, 169, 170, 173, 177, 178, 179]
def split : Second.Split 15 := ⟨3,13,0,9,0,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0x1001101201301401500000000000100200300000100200000000100200000100000100000100200300000000100000000000000100200300000000000000100200300400000000100200000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 139, 140, 145, 146, 147, 148, 152, 153, 154, 155, 157, 158, 162, 164, 166, 169, 170, 173, 177, 178, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=185) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 139, 140, 145, 146, 147, 148, 152, 153, 154, 155, 157, 158, 162, 164, 166, 169, 170, 173, 177, 178, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 3967 (start 22) gridRef17x880 := runRef17x880

theorem grid : Lift.gate 186 21 22 frame split 34679
    (Carrier.stop 186 schedule gridRef17x880) = true := by decide +kernel

theorem entered : Lift.Entry rule 34679 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-14,33,27⟩ 185 22 34679
    (Carrier.stop 186 schedule gridRef17x880) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34679 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34679 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 136, 139, 140, 145, 146, 147, 148, 152, 153, 154, 155, 157, 158, 162, 164, 166, 169, 170, 173, 177, 178, 179]

theorem transferred : RawEntry witness split 34679 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34679 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34679 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=34679) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34679+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=34679) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34679 frame ∧
      Highway (fun i => orbit v (34679+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x880
