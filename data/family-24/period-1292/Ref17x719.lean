import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x719 220 0x1001100000100000100000100200000100000000000000100000000000000000100000100200300000000000100000000000100000000000100000100000000100200300400000000100000100000000100000100000100200300400500000100200000100200300400500600700000000100000100200300400000000100000000000000000000000100200300000000000100000100200000000000000000100200000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 34 "" 16384 8901
#last_grid gridRef17x719 runRef17x719

namespace Ref17x719
def rule := Lift.literal 219 [15, 32, 49, 66, 83, 103, 107, 108, 111, 114, 115, 116, 117, 118, 121, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 137, 138, 143, 145, 146, 154, 157, 163, 165, 167, 168, 170, 172, 173, 178, 179, 181, 183, 184, 185, 187, 188, 189, 191, 192, 193, 197, 199, 200, 201, 202, 203, 205, 206, 207, 208, 210, 213, 215, 217]
def split : Second.Split 15 := ⟨3,2,15,9,11,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-29,21),.west⟩
def schedule := 0x1001100000100000100000100200000100000000000000100000000000000000100000100200300000000000100000000000100000000000100000100000000100200300400000000100000100000000100000100000100200300400500000100200000100200300400500600700000000100000100200300400000000100000000000000000000000100200300000000000100000100200000000000000000100200000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[15, 32, 49, 66, 83, 103, 107, 108, 111, 114, 115, 116, 117, 118, 121, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 137, 138, 143, 145, 146, 154, 157, 163, 165, 167, 168, 170, 172, 173, 178, 179, 181, 183, 184, 185, 187, 188, 189, 191, 192, 193, 197, 199, 200, 201, 202, 203, 205, 206, 207, 208, 210, 213, 215, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=219) (rs:=[15, 32, 49, 66, 83, 103, 107, 108, 111, 114, 115, 116, 117, 118, 121, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 137, 138, 143, 145, 146, 154, 157, 163, 165, 167, 168, 170, 172, 173, 178, 179, 181, 183, 184, 185, 187, 188, 189, 191, 192, 193, 197, 199, 200, 201, 202, 203, 205, 206, 207, 208, 210, 213, 215, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 8901 (start 34) gridRef17x719 := runRef17x719

theorem grid : Lift.gate 220 24 34 frame split 87786
    (Carrier.stop 220 schedule gridRef17x719) = true := by decide +kernel

theorem entered : Lift.Entry rule 87786 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-30,-14,44,48⟩ 219 34 87786
    (Carrier.stop 220 schedule gridRef17x719) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87786 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87786 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [15, 32, 49, 66, 83, 103, 107, 108, 111, 114, 115, 116, 117, 118, 121, 123, 124, 125, 129, 130, 131, 132, 133, 134, 135, 137, 138, 143, 145, 146, 154, 157, 163, 165, 167, 168, 170, 172, 173, 178, 179, 181, 183, 184, 185, 187, 188, 189, 191, 192, 193, 197, 199, 200, 201, 202, 203, 205, 206, 207, 208, 210, 213, 215, 217]

theorem transferred : RawEntry witness split 87786 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87786 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87786 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=87786) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87786+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=87786) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87786 frame ∧
      Highway (fun i => orbit v (87786+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x719
