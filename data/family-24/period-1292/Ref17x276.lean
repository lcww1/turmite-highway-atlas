import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x276 238 0x1001101200000000000000100000000000000000000100000100200300400500000100000000100200000000100000000100200300400500600700800000100000100200000100200300400000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 5321
#last_grid gridRef17x276 runRef17x276

namespace Ref17x276
def rule := Lift.literal 237 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 192, 195, 197, 206, 207, 209, 210, 213, 214, 216, 222, 224, 225, 226, 227, 228, 229, 231, 232, 233, 234]
def split : Second.Split 15 := ⟨1,3,4,11,10,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-20),.east⟩
def schedule := 0x1001101200000000000000100000000000000000000100000100200300400500000100000000100200000000100000000100200300400500600700800000100000100200000100200300400000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 192, 195, 197, 206, 207, 209, 210, 213, 214, 216, 222, 224, 225, 226, 227, 228, 229, 231, 232, 233, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=237) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 192, 195, 197, 206, 207, 209, 210, 213, 214, 216, 222, 224, 225, 226, 227, 228, 229, 231, 232, 233, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 5321 (start 23) gridRef17x276 := runRef17x276

theorem grid : Lift.gate 238 16 23 frame split 69024
    (Carrier.stop 238 schedule gridRef17x276) = true := by decide +kernel

theorem entered : Lift.Entry rule 69024 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-24,34,43⟩ 237 23 69024
    (Carrier.stop 238 schedule gridRef17x276) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69024 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69024 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 192, 195, 197, 206, 207, 209, 210, 213, 214, 216, 222, 224, 225, 226, 227, 228, 229, 231, 232, 233, 234]

theorem transferred : RawEntry witness split 69024 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69024 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69024 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=69024) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69024+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=69024) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69024 frame ∧
      Highway (fun i => orbit v (69024+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x276
