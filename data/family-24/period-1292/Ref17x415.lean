import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x415 205 0x1000000000100200000000100000000000100000100000000000100200300400500600700000100000100200000100000100200300000000100000000100000000100200300000000100000000000000100200000100000100000000000000000000100200300000100000100200300400000100200300000100200000100000100000100000000100200000000100000100000100000000000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 6134
#last_grid gridRef17x415 runRef17x415

namespace Ref17x415
def rule := Lift.literal 204 [15, 32, 49, 66, 83, 103, 104, 105, 107, 109, 111, 112, 115, 116, 118, 120, 122, 125, 129, 134, 136, 140, 141, 142, 143, 144, 145, 147, 149, 152, 153, 154, 155, 157, 158, 162, 163, 165, 166, 168, 169, 173, 175, 178, 180, 188, 189, 190, 192, 194, 195, 196, 198, 199, 202, 203]
def split : Second.Split 15 := ⟨1,11,15,11,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,22),.west⟩
def schedule := 0x1000000000100200000000100000000000100000100000000000100200300400500600700000100000100200000100000100200300000000100000000100000000100200300000000100000000000000100200000100000100000000000000000000100200300000100000100200300400000100200300000100200000100000100000100000000100200000000100000100000100000000000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[15, 32, 49, 66, 83, 103, 104, 105, 107, 109, 111, 112, 115, 116, 118, 120, 122, 125, 129, 134, 136, 140, 141, 142, 143, 144, 145, 147, 149, 152, 153, 154, 155, 157, 158, 162, 163, 165, 166, 168, 169, 173, 175, 178, 180, 188, 189, 190, 192, 194, 195, 196, 198, 199, 202, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=204) (rs:=[15, 32, 49, 66, 83, 103, 104, 105, 107, 109, 111, 112, 115, 116, 118, 120, 122, 125, 129, 134, 136, 140, 141, 142, 143, 144, 145, 147, 149, 152, 153, 154, 155, 157, 158, 162, 163, 165, 166, 168, 169, 173, 175, 178, 180, 188, 189, 190, 192, 194, 195, 196, 198, 199, 202, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 6134 (start 19) gridRef17x415 := runRef17x415

theorem grid : Lift.gate 205 19 19 frame split 68608
    (Carrier.stop 205 schedule gridRef17x415) = true := by decide +kernel

theorem entered : Lift.Entry rule 68608 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-15,32,45⟩ 204 19 68608
    (Carrier.stop 205 schedule gridRef17x415) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68608 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68608 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [15, 32, 49, 66, 83, 103, 104, 105, 107, 109, 111, 112, 115, 116, 118, 120, 122, 125, 129, 134, 136, 140, 141, 142, 143, 144, 145, 147, 149, 152, 153, 154, 155, 157, 158, 162, 163, 165, 166, 168, 169, 173, 175, 178, 180, 188, 189, 190, 192, 194, 195, 196, 198, 199, 202, 203]

theorem transferred : RawEntry witness split 68608 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68608 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68608 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=68608) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68608+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=68608) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68608 frame ∧
      Highway (fun i => orbit v (68608+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x415
