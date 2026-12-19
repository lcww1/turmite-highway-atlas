import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1067 234 0x1001101201301401501601701800000000000100200000100200000000100000100200300000100000100200300000100000100200300000100000000100000000000000000000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 5365
#last_grid gridRef17x1067 runRef17x1067

namespace Ref17x1067
def rule := Lift.literal 233 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 209, 213, 215, 216, 219, 222, 223, 224]
def split : Second.Split 15 := ⟨8,3,4,4,10,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-20),.east⟩
def schedule := 0x1001101201301401501601701800000000000100200000100200000000100000100200300000100000100200300000100000100200300000100000000100000000000000000000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 209, 213, 215, 216, 219, 222, 223, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=233) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 209, 213, 215, 216, 219, 222, 223, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 5365 (start 23) gridRef17x1067 := runRef17x1067

theorem grid : Lift.gate 234 16 23 frame split 64644
    (Carrier.stop 234 schedule gridRef17x1067) = true := by decide +kernel

theorem entered : Lift.Entry rule 64644 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-24,31,43⟩ 233 23 64644
    (Carrier.stop 234 schedule gridRef17x1067) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64644 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64644 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 209, 213, 215, 216, 219, 222, 223, 224]

theorem transferred : RawEntry witness split 64644 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64644 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64644 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=64644) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64644+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=64644) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64644 frame ∧
      Highway (fun i => orbit v (64644+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1067
