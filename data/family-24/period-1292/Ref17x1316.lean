import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1316 244 0x1001101201301401501601700000000100200000000000100000100000000100000000000100000000000100000000100200000100200300400500000100000100000000000000000100200000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 6174
#last_grid gridRef17x1316 runRef17x1316

namespace Ref17x1316
def rule := Lift.literal 243 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 196, 197, 198, 199, 200, 202, 204, 210, 213, 214, 216, 217, 218, 220, 221, 222, 224, 225, 227, 229, 230, 231, 234, 235]
def split : Second.Split 15 := ⟨7,1,11,5,12,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1001101201301401501601700000000100200000000000100000100000000100000000000100000000000100000000100200000100200300400500000100000100000000000000000100200000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 196, 197, 198, 199, 200, 202, 204, 210, 213, 214, 216, 217, 218, 220, 221, 222, 224, 225, 227, 229, 230, 231, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=243) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 196, 197, 198, 199, 200, 202, 204, 210, 213, 214, 216, 217, 218, 220, 221, 222, 224, 225, 227, 229, 230, 231, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 6174 (start 23) gridRef17x1316 := runRef17x1316

theorem grid : Lift.gate 244 15 23 frame split 67922
    (Carrier.stop 244 schedule gridRef17x1316) = true := by decide +kernel

theorem entered : Lift.Entry rule 67922 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-22,33,42⟩ 243 23 67922
    (Carrier.stop 244 schedule gridRef17x1316) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67922 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67922 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 196, 197, 198, 199, 200, 202, 204, 210, 213, 214, 216, 217, 218, 220, 221, 222, 224, 225, 227, 229, 230, 231, 234, 235]

theorem transferred : RawEntry witness split 67922 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67922 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67922 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=67922) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67922+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=67922) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67922 frame ∧
      Highway (fun i => orbit v (67922+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1316
