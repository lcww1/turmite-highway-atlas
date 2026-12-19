import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x519 158 0xe00000000100200000000000000000000100200000000100200000100200300400000000100200300400000000000000000100000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2563
#last_grid gridRef15x519 runRef15x519

namespace Ref15x519
def rule := Lift.literal 157 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 147, 148, 149, 150, 151, 152, 155, 156]
def split : Second.Split 13 := ⟨3,1,1,7,10,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xe00000000100200000000000000000000100200000000100200000100200300400000000100200300400000000000000000100000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 147, 148, 149, 150, 151, 152, 155, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=157) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 147, 148, 149, 150, 151, 152, 155, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 2563 (start 11) gridRef15x519 := runRef15x519

theorem grid : Lift.gate 158 17 11 frame split 28340
    (Carrier.stop 158 schedule gridRef15x519) = true := by decide +kernel

theorem entered : Lift.Entry rule 28340 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,33,27⟩ 157 11 28340
    (Carrier.stop 158 schedule gridRef15x519) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28340 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28340 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 156 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 126, 127, 128, 129, 134, 135, 140, 143, 144, 147, 148, 149, 150, 151, 152, 155, 156]

theorem transferred : RawEntry witness split 28340 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28340 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28340 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=28340) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28340+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=28340) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28340 frame ∧
      Highway (fun i => orbit v (28340+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x519
