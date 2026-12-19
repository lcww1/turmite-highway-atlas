import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1291 243 0x1001100000000100000100200000100000100000000100200300000000100000000000100000000100200300400000000100200000000000000000100000100200000000100200300400000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 6634
#last_grid gridRef17x1291 runRef17x1291

namespace Ref17x1291
def rule := Lift.literal 242 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 211, 212, 217, 218, 220, 221, 222, 224, 225, 229, 230, 232, 234, 237, 239, 240]
def split : Second.Split 15 := ⟨5,10,11,7,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1001100000000100000100200000100000100000000100200300000000100000000000100000000100200300400000000100200000000000000000100000100200000000100200300400000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 211, 212, 217, 218, 220, 221, 222, 224, 225, 229, 230, 232, 234, 237, 239, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=242) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 211, 212, 217, 218, 220, 221, 222, 224, 225, 229, 230, 232, 234, 237, 239, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 6634 (start 23) gridRef17x1291 := runRef17x1291

theorem grid : Lift.gate 243 15 23 frame split 68078
    (Carrier.stop 243 schedule gridRef17x1291) = true := by decide +kernel

theorem entered : Lift.Entry rule 68078 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-22,30,46⟩ 242 23 68078
    (Carrier.stop 243 schedule gridRef17x1291) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68078 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68078 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 198, 199, 202, 204, 205, 206, 207, 208, 211, 212, 217, 218, 220, 221, 222, 224, 225, 229, 230, 232, 234, 237, 239, 240]

theorem transferred : RawEntry witness split 68078 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68078 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68078 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=68078) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68078+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=68078) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68078 frame ∧
      Highway (fun i => orbit v (68078+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1291
