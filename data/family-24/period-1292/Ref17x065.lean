import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x065 238 0x1001101200000100000000000000000100000100000100200000000100200300400000100000000000000100200300000100000100200000100000000100000100200300000100200300400000100000000000000100200300000100200000000100200000000100000100000100000100200000000000000000000000000100200000100000100200000100200300400500600000000100200000100200300400000100200000000100000000100000100000100000100000000000100200300400000000000100200000100000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 20 "" 16384 11381
#last_grid gridRef17x065 runRef17x065

namespace Ref17x065
def rule := Lift.literal 237 [15, 32, 49, 66, 83, 100, 101, 103, 106, 107, 108, 113, 114, 115, 117, 119, 121, 123, 124, 126, 127, 130, 135, 138, 139, 146, 149, 151, 154, 155, 156, 157, 158, 159, 160, 161, 164, 166, 168, 170, 171, 174, 175, 178, 182, 183, 184, 185, 187, 192, 196, 198, 199, 201, 204, 206, 210, 211, 212, 213, 215, 220, 221, 224, 226, 228, 229, 230, 231, 232, 234]
def split : Second.Split 15 := ⟨0,4,1,12,9,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,24),.north⟩
def schedule := 0x1001101200000100000000000000000100000100000100200000000100200300400000100000000000000100200300000100000100200000100000000100000100200300000100200300400000100000000000000100200300000100200000000100200000000100000100000100000100200000000000000000000000000100200000100000100200000100200300400500600000000100200000100200300400000100200000000100000000100000100000100000100000000000100200300400000000000100200000100000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[15, 32, 49, 66, 83, 100, 101, 103, 106, 107, 108, 113, 114, 115, 117, 119, 121, 123, 124, 126, 127, 130, 135, 138, 139, 146, 149, 151, 154, 155, 156, 157, 158, 159, 160, 161, 164, 166, 168, 170, 171, 174, 175, 178, 182, 183, 184, 185, 187, 192, 196, 198, 199, 201, 204, 206, 210, 211, 212, 213, 215, 220, 221, 224, 226, 228, 229, 230, 231, 232, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=237) (rs:=[15, 32, 49, 66, 83, 100, 101, 103, 106, 107, 108, 113, 114, 115, 117, 119, 121, 123, 124, 126, 127, 130, 135, 138, 139, 146, 149, 151, 154, 155, 156, 157, 158, 159, 160, 161, 164, 166, 168, 170, 171, 174, 175, 178, 182, 183, 184, 185, 187, 192, 196, 198, 199, 201, 204, 206, 210, 211, 212, 213, 215, 220, 221, 224, 226, 228, 229, 230, 231, 232, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 11381 (start 20) gridRef17x065 := runRef17x065

theorem grid : Lift.gate 238 13 20 frame split 93957
    (Carrier.stop 238 schedule gridRef17x065) = true := by decide +kernel

theorem entered : Lift.Entry rule 93957 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-20,38,46⟩ 237 20 93957
    (Carrier.stop 238 schedule gridRef17x065) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93957 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93957 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [15, 32, 49, 66, 83, 100, 101, 103, 106, 107, 108, 113, 114, 115, 117, 119, 121, 123, 124, 126, 127, 130, 135, 138, 139, 146, 149, 151, 154, 155, 156, 157, 158, 159, 160, 161, 164, 166, 168, 170, 171, 174, 175, 178, 182, 183, 184, 185, 187, 192, 196, 198, 199, 201, 204, 206, 210, 211, 212, 213, 215, 220, 221, 224, 226, 228, 229, 230, 231, 232, 234]

theorem transferred : RawEntry witness split 93957 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93957 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93957 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=93957) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93957+i)) 1292 (2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=93957) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93957 frame ∧
      Highway (fun i => orbit v (93957+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x065
