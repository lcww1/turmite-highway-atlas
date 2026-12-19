import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x095 170 0x1000000100200300400000000000000100000000100000000100200000000000000100000000000100000100000000000000100200000100000000100200000100000100000000100000100000000100000000000000000000100000100000100200300400500000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 17 "" 16384 2865
#last_grid gridRef17x095 runRef17x095

namespace Ref17x095
def rule := Lift.literal 169 [15, 32, 49, 66, 83, 99, 100, 101, 107, 109, 111, 112, 113, 114, 115, 116, 118, 119, 121, 123, 124, 126, 128, 131, 132, 134, 137, 138, 139, 140, 142, 144, 145, 146, 148, 149, 150, 151, 154, 155, 157, 158, 160, 161, 162, 163, 168]
def split : Second.Split 15 := ⟨0,5,15,12,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000100200300400000000000000100000000100000000100200000000000000100000000000100000100000000000000100200000100000000100200000100000100000000100000100000000100000000000000000000100000100000100200300400500000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 107, 109, 111, 112, 113, 114, 115, 116, 118, 119, 121, 123, 124, 126, 128, 131, 132, 134, 137, 138, 139, 140, 142, 144, 145, 146, 148, 149, 150, 151, 154, 155, 157, 158, 160, 161, 162, 163, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=169) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 107, 109, 111, 112, 113, 114, 115, 116, 118, 119, 121, 123, 124, 126, 128, 131, 132, 134, 137, 138, 139, 140, 142, 144, 145, 146, 148, 149, 150, 151, 154, 155, 157, 158, 160, 161, 162, 163, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 2865 (start 17) gridRef17x095 := runRef17x095

theorem grid : Lift.gate 170 13 17 frame split 39379
    (Carrier.stop 170 schedule gridRef17x095) = true := by decide +kernel

theorem entered : Lift.Entry rule 39379 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,36,29⟩ 169 17 39379
    (Carrier.stop 170 schedule gridRef17x095) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39379 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39379 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [15, 32, 49, 66, 83, 99, 100, 101, 107, 109, 111, 112, 113, 114, 115, 116, 118, 119, 121, 123, 124, 126, 128, 131, 132, 134, 137, 138, 139, 140, 142, 144, 145, 146, 148, 149, 150, 151, 154, 155, 157, 158, 160, 161, 162, 163, 168]

theorem transferred : RawEntry witness split 39379 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39379 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39379 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=39379) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39379+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=39379) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39379 frame ∧
      Highway (fun i => orbit v (39379+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x095
