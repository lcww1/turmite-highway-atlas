import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x735 233 0xf00000100000100000000100000000000000000100200000100000000100200300000100000000000000000000100200300400500000000000000000100200300400000100000100000000000100000000000100000000000000100200300000000000000000000100000100000000100200000000000100200300400500600700800000000100200000100200300400000100200300000000000100000000100000100000000000100200300000100200300000100200000000100000000100200000100000000100200300400500600000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 23 "" 16384 8106
#last_grid gridRef16x735 runRef16x735

namespace Ref16x735
def rule := Lift.literal 232 [14, 30, 46, 62, 78, 93, 100, 101, 103, 106, 107, 109, 110, 113, 117, 121, 122, 123, 125, 127, 128, 130, 131, 132, 136, 141, 144, 145, 154, 155, 156, 159, 160, 162, 164, 165, 166, 167, 168, 169, 173, 174, 175, 176, 178, 179, 180, 182, 183, 184, 186, 188, 193, 194, 195, 196, 197, 203, 204, 205, 206, 207, 208, 210, 214, 215, 217, 220, 221, 222, 223, 224, 226, 227, 229, 231]
def split : Second.Split 14 := ⟨3,10,0,8,2,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0xf00000100000100000000100000000000000000100200000100000000100200300000100000000000000000000100200300400500000000000000000100200300400000100000100000000000100000000000100000000000000100200300000000000000000000100000100000000100200000000000100200300400500600700800000000100200000100200300400000100200300000000000100000000100000100000000000100200300000100200300000100200000000100000000100200000100000000100200300400500600000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[14, 30, 46, 62, 78, 93, 100, 101, 103, 106, 107, 109, 110, 113, 117, 121, 122, 123, 125, 127, 128, 130, 131, 132, 136, 141, 144, 145, 154, 155, 156, 159, 160, 162, 164, 165, 166, 167, 168, 169, 173, 174, 175, 176, 178, 179, 180, 182, 183, 184, 186, 188, 193, 194, 195, 196, 197, 203, 204, 205, 206, 207, 208, 210, 214, 215, 217, 220, 221, 222, 223, 224, 226, 227, 229, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=232) (rs:=[14, 30, 46, 62, 78, 93, 100, 101, 103, 106, 107, 109, 110, 113, 117, 121, 122, 123, 125, 127, 128, 130, 131, 132, 136, 141, 144, 145, 154, 155, 156, 159, 160, 162, 164, 165, 166, 167, 168, 169, 173, 174, 175, 176, 178, 179, 180, 182, 183, 184, 186, 188, 193, 194, 195, 196, 197, 203, 204, 205, 206, 207, 208, 210, 214, 215, 217, 220, 221, 222, 223, 224, 226, 227, 229, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 8106 (start 23) gridRef16x735 := runRef16x735

theorem grid : Lift.gate 233 15 23 frame split 72882
    (Carrier.stop 233 schedule gridRef16x735) = true := by decide +kernel

theorem entered : Lift.Entry rule 72882 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-20,40,37⟩ 232 23 72882
    (Carrier.stop 233 schedule gridRef16x735) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72882 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72882 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [14, 30, 46, 62, 78, 93, 100, 101, 103, 106, 107, 109, 110, 113, 117, 121, 122, 123, 125, 127, 128, 130, 131, 132, 136, 141, 144, 145, 154, 155, 156, 159, 160, 162, 164, 165, 166, 167, 168, 169, 173, 174, 175, 176, 178, 179, 180, 182, 183, 184, 186, 188, 193, 194, 195, 196, 197, 203, 204, 205, 206, 207, 208, 210, 214, 215, 217, 220, 221, 222, 223, 224, 226, 227, 229, 231]

theorem transferred : RawEntry witness split 72882 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72882 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72882 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72882) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72882+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72882) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72882 frame ∧
      Highway (fun i => orbit v (72882+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x735
