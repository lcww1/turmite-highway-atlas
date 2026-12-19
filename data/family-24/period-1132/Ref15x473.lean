import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x473 167 0xe00f00000100200000100200300000100000000100200300000000100200000000000100200000000100000000000000100000000100000000100200300400500600000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 4023
#last_grid gridRef15x473 runRef15x473

namespace Ref15x473
def rule := Lift.literal 166 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 122, 129, 130, 132, 133, 135, 136, 137, 138, 140, 141, 144, 145, 146, 149, 150, 154, 155, 157, 161, 164]
def split : Second.Split 13 := ⟨8,2,2,2,9,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00f00000100200000100200300000100000000100200300000000100200000000000100200000000100000000000000100000000100000000100200300400500600000100000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 167 schedule :=
  Lift.checked (k:=166) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 122, 129, 130, 132, 133, 135, 136, 137, 138, 140, 141, 144, 145, 146, 149, 150, 154, 155, 157, 161, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=166) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 122, 129, 130, 132, 133, 135, 136, 137, 138, 140, 141, 144, 145, 146, 149, 150, 154, 155, 157, 161, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 167 schedule 4023 (start 18) gridRef15x473 := runRef15x473

theorem grid : Lift.gate 167 14 18 frame split 35743
    (Carrier.stop 167 schedule gridRef15x473) = true := by decide +kernel

theorem entered : Lift.Entry rule 35743 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-13,31,33⟩ 166 18 35743
    (Carrier.stop 167 schedule gridRef15x473) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35743 ≤ 166 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35743 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 122, 129, 130, 132, 133, 135, 136, 137, 138, 140, 141, 144, 145, 146, 149, 150, 154, 155, 157, 161, 164]

theorem transferred : RawEntry witness split 35743 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35743 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35743 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=35743) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35743+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=35743) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 166 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35743 frame ∧
      Highway (fun i => orbit v (35743+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=166) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x473
