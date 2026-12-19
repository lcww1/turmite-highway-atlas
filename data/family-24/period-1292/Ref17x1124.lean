import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1124 226 0x1000000100200000100200000000100200300000000000100000000000000100000000100200000100000100000100200300000000100000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 4972
#last_grid gridRef17x1124 runRef17x1124

namespace Ref17x1124
def rule := Lift.literal 225 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 191, 192, 196, 198, 200, 203, 204, 206, 207, 208, 209, 211, 212, 213, 217, 218, 221, 224]
def split : Second.Split 15 := ⟨7,13,11,5,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1000000100200000100200000000100200300000000000100000000000000100000000100200000100000100000100200300000000100000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 191, 192, 196, 198, 200, 203, 204, 206, 207, 208, 209, 211, 212, 213, 217, 218, 221, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=225) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 191, 192, 196, 198, 200, 203, 204, 206, 207, 208, 209, 211, 212, 213, 217, 218, 221, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 4972 (start 21) gridRef17x1124 := runRef17x1124

theorem grid : Lift.gate 226 15 21 frame split 58146
    (Carrier.stop 226 schedule gridRef17x1124) = true := by decide +kernel

theorem entered : Lift.Entry rule 58146 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-22,34,40⟩ 225 21 58146
    (Carrier.stop 226 schedule gridRef17x1124) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58146 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58146 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 191, 192, 196, 198, 200, 203, 204, 206, 207, 208, 209, 211, 212, 213, 217, 218, 221, 224]

theorem transferred : RawEntry witness split 58146 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58146 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58146 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=58146) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58146+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=58146) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58146 frame ∧
      Highway (fun i => orbit v (58146+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1124
