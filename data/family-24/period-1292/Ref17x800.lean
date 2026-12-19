import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x800 205 0x1001100000100000000000000100200000000000000100200300000100200000000100000100200300400500600000100200300000100200300000000000000100200000100000000100000100200000000100200000000000000000100000000100200000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 4654
#last_grid gridRef17x800 runRef17x800

namespace Ref17x800
def rule := Lift.literal 204 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 152, 155, 157, 158, 160, 163, 164, 165, 166, 170, 174, 181, 183, 184, 187, 191, 192, 193, 194, 197, 198, 199, 200, 202]
def split : Second.Split 15 := ⟨9,5,15,3,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1001100000100000000000000100200000000000000100200300000100200000000100000100200300400500600000100200300000100200300000000000000100200000100000000100000100200000000100200000000000000000100000000100200000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 152, 155, 157, 158, 160, 163, 164, 165, 166, 170, 174, 181, 183, 184, 187, 191, 192, 193, 194, 197, 198, 199, 200, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=204) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 152, 155, 157, 158, 160, 163, 164, 165, 166, 170, 174, 181, 183, 184, 187, 191, 192, 193, 194, 197, 198, 199, 200, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 4654 (start 23) gridRef17x800 := runRef17x800

theorem grid : Lift.gate 205 19 23 frame split 41673
    (Carrier.stop 205 schedule gridRef17x800) = true := by decide +kernel

theorem entered : Lift.Entry rule 41673 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-13,32,28⟩ 204 23 41673
    (Carrier.stop 205 schedule gridRef17x800) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41673 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41673 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 152, 155, 157, 158, 160, 163, 164, 165, 166, 170, 174, 181, 183, 184, 187, 191, 192, 193, 194, 197, 198, 199, 200, 202]

theorem transferred : RawEntry witness split 41673 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41673 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41673 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=41673) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41673+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=41673) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41673 frame ∧
      Highway (fun i => orbit v (41673+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x800
