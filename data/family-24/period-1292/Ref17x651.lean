import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x651 256 0x1000000100200000100000000100000100000000000000100000100000100200300400500000100200000000100000100200300400500000000000100000100000100000000000100000100200300000100000100200300000100000000100000000000000000000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 9986
#last_grid gridRef17x651 runRef17x651

namespace Ref17x651
def rule := Lift.literal 255 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 209, 210, 211, 213, 215, 217, 218, 219, 225, 227, 228, 231, 237, 239, 241, 242, 243, 244, 246, 248, 249, 251, 254]
def split : Second.Split 15 := ⟨2,12,11,10,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-21),.east⟩
def schedule := 0x1000000100200000100000000100000100000000000000100000100000100200300400500000100200000000100000100200300400500000000000100000100000100000000000100000100200300000100000100200300000100000000100000000000000000000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 256 schedule :=
  Lift.checked (k:=255) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 209, 210, 211, 213, 215, 217, 218, 219, 225, 227, 228, 231, 237, 239, 241, 242, 243, 244, 246, 248, 249, 251, 254]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=255) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 209, 210, 211, 213, 215, 217, 218, 219, 225, 227, 228, 231, 237, 239, 241, 242, 243, 244, 246, 248, 249, 251, 254]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 256 schedule 9986 (start 23) gridRef17x651 := runRef17x651

theorem grid : Lift.gate 256 15 23 frame split 89906
    (Carrier.stop 256 schedule gridRef17x651) = true := by decide +kernel

theorem entered : Lift.Entry rule 89906 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-24,34,46⟩ 255 23 89906
    (Carrier.stop 256 schedule gridRef17x651) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 89906 ≤ 255 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 89906 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 254 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 195, 197, 201, 203, 207, 209, 210, 211, 213, 215, 217, 218, 219, 225, 227, 228, 231, 237, 239, 241, 242, 243, 244, 246, 248, 249, 251, 254]

theorem transferred : RawEntry witness split 89906 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 89906 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 89906 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=89906) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (89906+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=89906) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 255 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 89906 frame ∧
      Highway (fun i => orbit v (89906+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=255) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x651
