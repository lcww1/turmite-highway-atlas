import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x862 248 0x1001100000100200300000000000000100200000000000000000100200000100000100200000000100200300400000000100000000000100200300400000100200000100200300000100200300400500600000000100200300000000100200000100200300400500000100200300400500600000000100000000000100200300400000000000000000000100000000000100000000100200000000100200300000100000000100200300000100200000100200300000100000000100000100000100000000000000100200300400500600700000000100200000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 13 "" 16384 7961
#last_grid gridRef17x862 runRef17x862

namespace Ref17x862
def rule := Lift.literal 247 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 184, 187, 188, 192, 193, 200, 204, 207, 212, 213, 214, 216, 217, 222, 223, 226, 228, 231, 232, 233, 234, 235, 238, 239, 240, 241, 245]
def split : Second.Split 15 := ⟨3,11,14,9,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-12),.east⟩
def schedule := 0x1001100000100200300000000000000100200000000000000000100200000100000100200000000100200300400000000100000000000100200300400000100200000100200300000100200300400500600000000100200300000000100200000100200300400500000100200300400500600000000100000000000100200300400000000000000000000100000000000100000000100200000000100200300000100000000100200300000100200000100200300000100000000100000100000100000000000000100200300400500600700000000100200000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 248 schedule :=
  Lift.checked (k:=247) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 184, 187, 188, 192, 193, 200, 204, 207, 212, 213, 214, 216, 217, 222, 223, 226, 228, 231, 232, 233, 234, 235, 238, 239, 240, 241, 245]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=247) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 184, 187, 188, 192, 193, 200, 204, 207, 212, 213, 214, 216, 217, 222, 223, 226, 228, 231, 232, 233, 234, 235, 238, 239, 240, 241, 245]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 248 schedule 7961 (start 13) gridRef17x862 := runRef17x862

theorem grid : Lift.gate 248 20 13 frame split 67364
    (Carrier.stop 248 schedule gridRef17x862) = true := by decide +kernel

theorem entered : Lift.Entry rule 67364 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-20,35,38⟩ 247 13 67364
    (Carrier.stop 248 schedule gridRef17x862) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67364 ≤ 247 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67364 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 245 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 184, 187, 188, 192, 193, 200, 204, 207, 212, 213, 214, 216, 217, 222, 223, 226, 228, 231, 232, 233, 234, 235, 238, 239, 240, 241, 245]

theorem transferred : RawEntry witness split 67364 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67364 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67364 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=67364) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67364+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=67364) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 247 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67364 frame ∧
      Highway (fun i => orbit v (67364+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=247) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x862
