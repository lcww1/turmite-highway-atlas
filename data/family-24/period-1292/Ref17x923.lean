import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x923 240 0x1000000000000100000100000000100200300000000100200000100200000000100200300000000100000100200300000100000100000100200000000100000000000100000100200000000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 4716
#last_grid gridRef17x923 runRef17x923

namespace Ref17x923
def rule := Lift.literal 239 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 191, 194, 196, 197, 198, 200, 201, 204, 206, 208, 212, 214, 215, 219, 220, 223, 226, 227, 231, 232, 234, 236, 237, 238]
def split : Second.Split 15 := ⟨4,1,11,8,12,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1000000000000100000100000000100200300000000100200000100200000000100200300000000100000100200300000100000100000100200000000100000000000100000100200000000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 191, 194, 196, 197, 198, 200, 201, 204, 206, 208, 212, 214, 215, 219, 220, 223, 226, 227, 231, 232, 234, 236, 237, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=239) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 191, 194, 196, 197, 198, 200, 201, 204, 206, 208, 212, 214, 215, 219, 220, 223, 226, 227, 231, 232, 234, 236, 237, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 4716 (start 23) gridRef17x923 := runRef17x923

theorem grid : Lift.gate 240 15 23 frame split 53770
    (Carrier.stop 240 schedule gridRef17x923) = true := by decide +kernel

theorem entered : Lift.Entry rule 53770 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-22,30,42⟩ 239 23 53770
    (Carrier.stop 240 schedule gridRef17x923) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53770 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53770 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 191, 194, 196, 197, 198, 200, 201, 204, 206, 208, 212, 214, 215, 219, 220, 223, 226, 227, 231, 232, 234, 236, 237, 238]

theorem transferred : RawEntry witness split 53770 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53770 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53770 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=53770) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53770+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=53770) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53770 frame ∧
      Highway (fun i => orbit v (53770+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x923
