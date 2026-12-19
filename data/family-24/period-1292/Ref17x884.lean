import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x884 256 0x1001101201300000000000100200300000100200000000100000000100000000100200300400000100200000100000000000000100000100000000100000100000100000000000000100200000100200300400000000000100000100200300000000000100200000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 5709
#last_grid gridRef17x884 runRef17x884

namespace Ref17x884
def rule := Lift.literal 255 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 191, 192, 196, 198, 199, 200, 205, 208, 209, 210, 211, 213, 215, 217, 218, 220, 222, 223, 224, 225, 227, 230, 235, 236, 238, 239, 241, 242, 245, 249, 250, 251]
def split : Second.Split 15 := ⟨3,13,4,9,0,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-20),.east⟩
def schedule := 0x1001101201300000000000100200300000100200000000100000000100000000100200300400000100200000100000000000000100000100000000100000100000100000000000000100200000100200300400000000000100000100200300000000000100200000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 256 schedule :=
  Lift.checked (k:=255) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 191, 192, 196, 198, 199, 200, 205, 208, 209, 210, 211, 213, 215, 217, 218, 220, 222, 223, 224, 225, 227, 230, 235, 236, 238, 239, 241, 242, 245, 249, 250, 251]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=255) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 191, 192, 196, 198, 199, 200, 205, 208, 209, 210, 211, 213, 215, 217, 218, 220, 222, 223, 224, 225, 227, 230, 235, 236, 238, 239, 241, 242, 245, 249, 250, 251]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 256 schedule 5709 (start 23) gridRef17x884 := runRef17x884

theorem grid : Lift.gate 256 15 23 frame split 61520
    (Carrier.stop 256 schedule gridRef17x884) = true := by decide +kernel

theorem entered : Lift.Entry rule 61520 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-23,31,42⟩ 255 23 61520
    (Carrier.stop 256 schedule gridRef17x884) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61520 ≤ 255 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61520 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 251 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 191, 192, 196, 198, 199, 200, 205, 208, 209, 210, 211, 213, 215, 217, 218, 220, 222, 223, 224, 225, 227, 230, 235, 236, 238, 239, 241, 242, 245, 249, 250, 251]

theorem transferred : RawEntry witness split 61520 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61520 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61520 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=61520) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61520+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=61520) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 255 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61520 frame ∧
      Highway (fun i => orbit v (61520+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=255) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x884
