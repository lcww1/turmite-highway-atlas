import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x572 178 0xe00f01000000100200000000100000100200000100200000000000100000100200000100200300000100000100200000000100200000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 4998
#last_grid gridRef15x572 runRef15x572

namespace Ref15x572
def rule := Lift.literal 177 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 151, 155, 158, 160, 161, 162, 165, 168, 170, 171, 174]
def split : Second.Split 13 := ⟨3,4,12,7,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-3),.east⟩
def schedule := 0xe00f01000000100200000000100000100200000100200000000000100000100200000100200300000100000100200000000100200000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 151, 155, 158, 160, 161, 162, 165, 168, 170, 171, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=177) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 151, 155, 158, 160, 161, 162, 165, 168, 170, 171, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 4998 (start 13) gridRef15x572 := runRef15x572

theorem grid : Lift.gate 178 28 13 frame split 48474
    (Carrier.stop 178 schedule gridRef15x572) = true := by decide +kernel

theorem entered : Lift.Entry rule 48474 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-19,36,36⟩ 177 13 48474
    (Carrier.stop 178 schedule gridRef15x572) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48474 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48474 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 174 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 151, 155, 158, 160, 161, 162, 165, 168, 170, 171, 174]

theorem transferred : RawEntry witness split 48474 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48474 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48474 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=48474) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48474+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=48474) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48474 frame ∧
      Highway (fun i => orbit v (48474+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x572
