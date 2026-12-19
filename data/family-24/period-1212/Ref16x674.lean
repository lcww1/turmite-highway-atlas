import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x674 183 0xf01001101201301401501600000100000100200000000000100000000100200300000000100200000100000100000000000000000100200300400000100200000000000100200000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 4906
#last_grid gridRef16x674 runRef16x674

namespace Ref16x674
def rule := Lift.literal 182 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 143, 148, 149, 150, 151, 152, 154, 156, 159, 160, 164, 165, 167, 168, 169, 172, 174]
def split : Second.Split 14 := ⟨3,5,14,8,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xf01001101201301401501600000100000100200000000000100000000100200300000000100200000100000100000000000000000100200300400000100200000000000100200000100000000100000000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 143, 148, 149, 150, 151, 152, 154, 156, 159, 160, 164, 165, 167, 168, 169, 172, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=182) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 143, 148, 149, 150, 151, 152, 154, 156, 159, 160, 164, 165, 167, 168, 169, 172, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 4906 (start 24) gridRef16x674 := runRef16x674

theorem grid : Lift.gate 183 20 24 frame split 42413
    (Carrier.stop 183 schedule gridRef16x674) = true := by decide +kernel

theorem entered : Lift.Entry rule 42413 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-14,35,32⟩ 182 24 42413
    (Carrier.stop 183 schedule gridRef16x674) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42413 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42413 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 174 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 130, 132, 133, 135, 138, 139, 140, 143, 148, 149, 150, 151, 152, 154, 156, 159, 160, 164, 165, 167, 168, 169, 172, 174]

theorem transferred : RawEntry witness split 42413 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42413 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42413 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=42413) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42413+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=42413) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42413 frame ∧
      Highway (fun i => orbit v (42413+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x674
