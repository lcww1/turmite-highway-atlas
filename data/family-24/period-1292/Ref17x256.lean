import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x256 210 0x1001100000100200000100000100000100200000100000100000100200000100200300400000100000000100200000100000000100200000000000100200300400500600700800000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 5748
#last_grid gridRef17x256 runRef17x256

namespace Ref17x256
def rule := Lift.literal 209 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 176, 177, 179, 182, 183, 185, 190, 193, 195, 197, 200, 202, 204, 207]
def split : Second.Split 15 := ⟨11,11,15,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-8),.south⟩
def schedule := 0x1001100000100200000100000100000100200000100000100000100200000100200300400000100000000100200000100000000100200000000000100200300400500600700800000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 176, 177, 179, 182, 183, 185, 190, 193, 195, 197, 200, 202, 204, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=209) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 176, 177, 179, 182, 183, 185, 190, 193, 195, 197, 200, 202, 204, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 5748 (start 28) gridRef17x256 := runRef17x256

theorem grid : Lift.gate 210 19 28 frame split 50497
    (Carrier.stop 210 schedule gridRef17x256) = true := by decide +kernel

theorem entered : Lift.Entry rule 50497 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-15,39,32⟩ 209 28 50497
    (Carrier.stop 210 schedule gridRef17x256) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50497 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50497 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 171, 172, 173, 176, 177, 179, 182, 183, 185, 190, 193, 195, 197, 200, 202, 204, 207]

theorem transferred : RawEntry witness split 50497 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50497 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50497 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=50497) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50497+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=50497) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50497 frame ∧
      Highway (fun i => orbit v (50497+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x256
