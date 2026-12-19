import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1028 252 0x1001101200000100000100000100200300000100000100000100200000100200000000100200300400000100000000100000000000100000100200300000100200300000100200000100200300400000000100000000000000000100000100200000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 8074
#last_grid gridRef17x1028 runRef17x1028

namespace Ref17x1028
def rule := Lift.literal 251 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 207, 211, 215, 217, 218, 219, 221, 222, 224, 229, 230, 233, 236, 238, 240, 244, 246, 248]
def split : Second.Split 15 := ⟨8,5,11,4,8,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1001101200000100000100000100200300000100000100000100200000100200000000100200300400000100000000100000000000100000100200300000100200300000100200000100200300400000000100000000000000000100000100200000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 252 schedule :=
  Lift.checked (k:=251) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 207, 211, 215, 217, 218, 219, 221, 222, 224, 229, 230, 233, 236, 238, 240, 244, 246, 248]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=251) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 207, 211, 215, 217, 218, 219, 221, 222, 224, 229, 230, 233, 236, 238, 240, 244, 246, 248]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 252 schedule 8074 (start 25) gridRef17x1028 := runRef17x1028

theorem grid : Lift.gate 252 15 25 frame split 77610
    (Carrier.stop 252 schedule gridRef17x1028) = true := by decide +kernel

theorem entered : Lift.Entry rule 77610 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-22,35,45⟩ 251 25 77610
    (Carrier.stop 252 schedule gridRef17x1028) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77610 ≤ 251 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77610 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 248 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 190, 192, 193, 194, 195, 196, 198, 199, 204, 207, 211, 215, 217, 218, 219, 221, 222, 224, 229, 230, 233, 236, 238, 240, 244, 246, 248]

theorem transferred : RawEntry witness split 77610 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77610 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77610 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=77610) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77610+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=77610) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 251 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77610 frame ∧
      Highway (fun i => orbit v (77610+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=251) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1028
