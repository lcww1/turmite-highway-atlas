import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x843 245 0x1001101200000000000100200000100000100000000000000100200000000100200000100200300400500600000000100200300400500000100000100000100000000000100200000000000000000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 7069
#last_grid gridRef17x843 runRef17x843

namespace Ref17x843
def rule := Lift.literal 244 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 194, 195, 196, 197, 200, 201, 202, 204, 206, 208, 214, 215, 222, 225, 226, 229, 230, 231, 232, 234, 236, 239, 240, 241]
def split : Second.Split 15 := ⟨9,3,4,3,10,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-20),.east⟩
def schedule := 0x1001101200000000000100200000100000100000000000000100200000000100200000100200300400500600000000100200300400500000100000100000100000000000100200000000000000000000100000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 194, 195, 196, 197, 200, 201, 202, 204, 206, 208, 214, 215, 222, 225, 226, 229, 230, 231, 232, 234, 236, 239, 240, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=244) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 194, 195, 196, 197, 200, 201, 202, 204, 206, 208, 214, 215, 222, 225, 226, 229, 230, 231, 232, 234, 236, 239, 240, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 7069 (start 23) gridRef17x843 := runRef17x843

theorem grid : Lift.gate 245 16 23 frame split 74972
    (Carrier.stop 245 schedule gridRef17x843) = true := by decide +kernel

theorem entered : Lift.Entry rule 74972 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-24,34,43⟩ 244 23 74972
    (Carrier.stop 245 schedule gridRef17x843) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74972 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74972 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 192, 193, 194, 195, 196, 197, 200, 201, 202, 204, 206, 208, 214, 215, 222, 225, 226, 229, 230, 231, 232, 234, 236, 239, 240, 241]

theorem transferred : RawEntry witness split 74972 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74972 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74972 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=74972) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74972+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=74972) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74972 frame ∧
      Highway (fun i => orbit v (74972+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x843
