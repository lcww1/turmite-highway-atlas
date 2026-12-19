import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x687 210 0x1001100000000000100000000000100000000100000000100000000000000000100200300000000100000100000100000100200000000000100200300400500600700800900a00000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 5516
#last_grid gridRef17x687 runRef17x687

namespace Ref17x687
def rule := Lift.literal 209 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 178, 180, 182, 184, 185, 189, 190, 191, 192, 193, 195, 196, 198, 199, 201, 202, 203, 205, 206, 207]
def split : Second.Split 15 := ⟨3,0,15,9,13,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1001100000000000100000000000100000000100000000100000000000000000100200300000000100000100000100000100200000000000100200300400500600700800900a00000000100200000000100000100000100000100200300400500000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 178, 180, 182, 184, 185, 189, 190, 191, 192, 193, 195, 196, 198, 199, 201, 202, 203, 205, 206, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=209) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 178, 180, 182, 184, 185, 189, 190, 191, 192, 193, 195, 196, 198, 199, 201, 202, 203, 205, 206, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 5516 (start 23) gridRef17x687 := runRef17x687

theorem grid : Lift.gate 210 23 23 frame split 49781
    (Carrier.stop 210 schedule gridRef17x687) = true := by decide +kernel

theorem entered : Lift.Entry rule 49781 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-17,38,34⟩ 209 23 49781
    (Carrier.stop 210 schedule gridRef17x687) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49781 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49781 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 151, 153, 155, 157, 158, 161, 162, 173, 174, 175, 178, 180, 182, 184, 185, 189, 190, 191, 192, 193, 195, 196, 198, 199, 201, 202, 203, 205, 206, 207]

theorem transferred : RawEntry witness split 49781 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49781 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49781 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=49781) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49781+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=49781) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49781 frame ∧
      Highway (fun i => orbit v (49781+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x687
