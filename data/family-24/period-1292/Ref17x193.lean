import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x193 215 0x1001101201301401500000000000100000100000100200000100000000100200000100200000100000000000000000100000100000100200300000000000100000000100000100200300000100000100000100000000000000100000000100000000100200300400500600700000100000000100000100200300400000000100000100200300400000100000100200000100200300400500000100000100000100000100200300000100200000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 10227
#last_grid gridRef17x193 runRef17x193

namespace Ref17x193
def rule := Lift.literal 214 [15, 32, 49, 66, 83, 100, 103, 107, 109, 111, 113, 119, 122, 124, 129, 131, 132, 137, 139, 140, 142, 150, 151, 153, 154, 156, 157, 158, 159, 161, 163, 165, 169, 171, 172, 174, 175, 176, 180, 182, 184, 185, 186, 187, 188, 190, 193, 196, 197, 199, 202, 204, 206, 207, 208]
def split : Second.Split 15 := ⟨0,12,1,12,1,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(28,-26),.east⟩
def schedule := 0x1001101201301401500000000000100000100000100200000100000000100200000100200000100000000000000000100000100000100200300000000000100000000100000100200300000100000100000100000000000000100000000100000000100200300400500600700000100000000100000100200300400000000100000100200300400000100000100200000100200300400500000100000100000100000100200300000100200000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[15, 32, 49, 66, 83, 100, 103, 107, 109, 111, 113, 119, 122, 124, 129, 131, 132, 137, 139, 140, 142, 150, 151, 153, 154, 156, 157, 158, 159, 161, 163, 165, 169, 171, 172, 174, 175, 176, 180, 182, 184, 185, 186, 187, 188, 190, 193, 196, 197, 199, 202, 204, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=214) (rs:=[15, 32, 49, 66, 83, 100, 103, 107, 109, 111, 113, 119, 122, 124, 129, 131, 132, 137, 139, 140, 142, 150, 151, 153, 154, 156, 157, 158, 159, 161, 163, 165, 169, 171, 172, 174, 175, 176, 180, 182, 184, 185, 186, 187, 188, 190, 193, 196, 197, 199, 202, 204, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 10227 (start 28) gridRef17x193 := runRef17x193

theorem grid : Lift.gate 215 15 28 frame split 119604
    (Carrier.stop 215 schedule gridRef17x193) = true := by decide +kernel

theorem entered : Lift.Entry rule 119604 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-29,54,55⟩ 214 28 119604
    (Carrier.stop 215 schedule gridRef17x193) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 119604 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 119604 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [15, 32, 49, 66, 83, 100, 103, 107, 109, 111, 113, 119, 122, 124, 129, 131, 132, 137, 139, 140, 142, 150, 151, 153, 154, 156, 157, 158, 159, 161, 163, 165, 169, 171, 172, 174, 175, 176, 180, 182, 184, 185, 186, 187, 188, 190, 193, 196, 197, 199, 202, 204, 206, 207, 208]

theorem transferred : RawEntry witness split 119604 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 119604 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 119604 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=119604) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (119604+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=119604) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 119604 frame ∧
      Highway (fun i => orbit v (119604+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x193
