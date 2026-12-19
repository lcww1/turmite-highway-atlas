import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x132 256 0x1001101200000100200000000100200000100000100200300400000100200000000100000100200000000000000000000000000000100200000000100200300000000100200300000000000000000100000100200000000100200300400000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 24 "" 16384 10003
#last_grid gridRef17x132 runRef17x132

namespace Ref17x132
def rule := Lift.literal 255 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 212, 213, 217, 218, 221, 222, 223, 224, 225, 226, 227, 228, 229, 232, 234, 235, 238, 243, 245, 248, 249, 252]
def split : Second.Split 15 := ⟨0,8,4,12,5,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-20),.east⟩
def schedule := 0x1001101200000100200000000100200000100000100200300400000100200000000100000100200000000000000000000000000000100200000000100200300000000100200300000000000000000100000100200000000100200300400000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 256 schedule :=
  Lift.checked (k:=255) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 212, 213, 217, 218, 221, 222, 223, 224, 225, 226, 227, 228, 229, 232, 234, 235, 238, 243, 245, 248, 249, 252]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=255) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 212, 213, 217, 218, 221, 222, 223, 224, 225, 226, 227, 228, 229, 232, 234, 235, 238, 243, 245, 248, 249, 252]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 256 schedule 10003 (start 24) gridRef17x132 := runRef17x132

theorem grid : Lift.gate 256 15 24 frame split 90848
    (Carrier.stop 256 schedule gridRef17x132) = true := by decide +kernel

theorem entered : Lift.Entry rule 90848 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-23,31,50⟩ 255 24 90848
    (Carrier.stop 256 schedule gridRef17x132) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90848 ≤ 255 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90848 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 252 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 212, 213, 217, 218, 221, 222, 223, 224, 225, 226, 227, 228, 229, 232, 234, 235, 238, 243, 245, 248, 249, 252]

theorem transferred : RawEntry witness split 90848 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90848 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90848 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=90848) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90848+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=90848) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 255 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90848 frame ∧
      Highway (fun i => orbit v (90848+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=255) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x132
