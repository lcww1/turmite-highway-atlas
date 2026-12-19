import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1195 249 0x1000000100200300000000100200000000000000100000100000100200300000100000100000100200000100200000000100000000000100000000000000100200300000100200300400000000100000000000000000100000100200000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 5890
#last_grid gridRef17x1195 runRef17x1195

namespace Ref17x1195
def rule := Lift.literal 248 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 208, 209, 210, 211, 213, 214, 215, 217, 218, 221, 224, 226, 228, 232, 234, 236, 237, 238, 239, 242, 243, 247]
def split : Second.Split 15 := ⟨5,4,11,7,9,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1000000100200300000000100200000000000000100000100000100200300000100000100000100200000100200000000100000000000100000000000000100200300000100200300400000000100000000000000000100000100200000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 249 schedule :=
  Lift.checked (k:=248) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 208, 209, 210, 211, 213, 214, 215, 217, 218, 221, 224, 226, 228, 232, 234, 236, 237, 238, 239, 242, 243, 247]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=248) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 208, 209, 210, 211, 213, 214, 215, 217, 218, 221, 224, 226, 228, 232, 234, 236, 237, 238, 239, 242, 243, 247]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 249 schedule 5890 (start 23) gridRef17x1195 := runRef17x1195

theorem grid : Lift.gate 249 15 23 frame split 60514
    (Carrier.stop 249 schedule gridRef17x1195) = true := by decide +kernel

theorem entered : Lift.Entry rule 60514 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-22,30,45⟩ 248 23 60514
    (Carrier.stop 249 schedule gridRef17x1195) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60514 ≤ 248 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60514 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 247 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 208, 209, 210, 211, 213, 214, 215, 217, 218, 221, 224, 226, 228, 232, 234, 236, 237, 238, 239, 242, 243, 247]

theorem transferred : RawEntry witness split 60514 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60514 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60514 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=60514) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60514+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=60514) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 248 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60514 frame ∧
      Highway (fun i => orbit v (60514+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=248) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1195
