import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x882 219 0x1000000100200000100200000100200000000100000000100000000100200300000000000100000000100200300400500000100000000100200300000100200000100200300400000100000000100000100200000100000100000100000100000000100200000100000100200000100000000100000000100000000000000000000000100200300400500600000100000000100000000000100200000000000100200000000000100200300400500600000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 11967
#last_grid gridRef17x882 runRef17x882

namespace Ref17x882
def rule := Lift.literal 218 [15, 32, 49, 66, 83, 99, 101, 108, 109, 110, 113, 114, 115, 118, 119, 120, 122, 123, 125, 132, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 151, 154, 155, 157, 159, 161, 163, 166, 168, 169, 171, 176, 179, 183, 184, 186, 192, 193, 195, 196, 197, 201, 202, 204, 205, 207, 208, 211, 214, 217]
def split : Second.Split 15 := ⟨3,13,2,9,0,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,14),.north⟩
def schedule := 0x1000000100200000100200000100200000000100000000100000000100200300000000000100000000100200300400500000100000000100200300000100200000100200300400000100000000100000100200000100000100000100000100000000100200000100000100200000100000000100000000100000000000000000000000100200300400500600000100000000100000000000100200000000000100200000000000100200300400500600000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[15, 32, 49, 66, 83, 99, 101, 108, 109, 110, 113, 114, 115, 118, 119, 120, 122, 123, 125, 132, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 151, 154, 155, 157, 159, 161, 163, 166, 168, 169, 171, 176, 179, 183, 184, 186, 192, 193, 195, 196, 197, 201, 202, 204, 205, 207, 208, 211, 214, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=218) (rs:=[15, 32, 49, 66, 83, 99, 101, 108, 109, 110, 113, 114, 115, 118, 119, 120, 122, 123, 125, 132, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 151, 154, 155, 157, 159, 161, 163, 166, 168, 169, 171, 176, 179, 183, 184, 186, 192, 193, 195, 196, 197, 201, 202, 204, 205, 207, 208, 211, 214, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 11967 (start 28) gridRef17x882 := runRef17x882

theorem grid : Lift.gate 219 20 28 frame split 121577
    (Carrier.stop 219 schedule gridRef17x882) = true := by decide +kernel

theorem entered : Lift.Entry rule 121577 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-24,55,47⟩ 218 28 121577
    (Carrier.stop 219 schedule gridRef17x882) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 121577 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 121577 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [15, 32, 49, 66, 83, 99, 101, 108, 109, 110, 113, 114, 115, 118, 119, 120, 122, 123, 125, 132, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 151, 154, 155, 157, 159, 161, 163, 166, 168, 169, 171, 176, 179, 183, 184, 186, 192, 193, 195, 196, 197, 201, 202, 204, 205, 207, 208, 211, 214, 217]

theorem transferred : RawEntry witness split 121577 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 121577 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 121577 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=121577) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (121577+i)) 1292 (2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=121577) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 121577 frame ∧
      Highway (fun i => orbit v (121577+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x882
