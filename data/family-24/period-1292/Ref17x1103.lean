import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1103 247 0x1000000100200000000100200300000100000000000100200300000000100200000000000100200000100200300400000100200300000100200000000100000000100000100000100200000000000100000100200000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 11855
#last_grid gridRef17x1103 runRef17x1103

namespace Ref17x1103
def rule := Lift.literal 246 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 193, 195, 196, 197, 200, 202, 204, 205, 207, 208, 211, 215, 220, 223, 224, 225, 228, 229, 233, 234, 235, 237, 241, 242, 245]
def split : Second.Split 15 := ⟨4,12,15,8,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-22),.east⟩
def schedule := 0x1000000100200000000100200300000100000000000100200300000000100200000000000100200000100200300400000100200300000100200000000100000000100000100000100200000000000100000100200000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 247 schedule :=
  Lift.checked (k:=246) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 193, 195, 196, 197, 200, 202, 204, 205, 207, 208, 211, 215, 220, 223, 224, 225, 228, 229, 233, 234, 235, 237, 241, 242, 245]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=246) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 193, 195, 196, 197, 200, 202, 204, 205, 207, 208, 211, 215, 220, 223, 224, 225, 228, 229, 233, 234, 235, 237, 241, 242, 245]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 247 schedule 11855 (start 23) gridRef17x1103 := runRef17x1103

theorem grid : Lift.gate 247 15 23 frame split 114824
    (Carrier.stop 247 schedule gridRef17x1103) = true := by decide +kernel

theorem entered : Lift.Entry rule 114824 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-25,49,46⟩ 246 23 114824
    (Carrier.stop 247 schedule gridRef17x1103) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 114824 ≤ 246 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 114824 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 245 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 193, 195, 196, 197, 200, 202, 204, 205, 207, 208, 211, 215, 220, 223, 224, 225, 228, 229, 233, 234, 235, 237, 241, 242, 245]

theorem transferred : RawEntry witness split 114824 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 114824 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 114824 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=114824) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (114824+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=114824) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 246 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 114824 frame ∧
      Highway (fun i => orbit v (114824+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=246) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1103
