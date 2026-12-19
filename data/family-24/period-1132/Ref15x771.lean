import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x771 162 0xe00f00000100000100000100200300000100000100200000000100200000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 4700
#last_grid gridRef15x771 runRef15x771

namespace Ref15x771
def rule := Lift.literal 161 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 151, 155, 157, 159]
def split : Second.Split 13 := ⟨6,4,12,4,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-1),.east⟩
def schedule := 0xe00f00000100000100000100200300000100000100200000000100200000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 151, 155, 157, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=161) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 151, 155, 157, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 4700 (start 13) gridRef15x771 := runRef15x771

theorem grid : Lift.gate 162 30 13 frame split 50022
    (Carrier.stop 162 schedule gridRef15x771) = true := by decide +kernel

theorem entered : Lift.Entry rule 50022 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-19,34,41⟩ 161 13 50022
    (Carrier.stop 162 schedule gridRef15x771) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50022 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50022 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 145, 146, 149, 151, 155, 157, 159]

theorem transferred : RawEntry witness split 50022 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50022 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50022 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=50022) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50022+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=50022) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50022 frame ∧
      Highway (fun i => orbit v (50022+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x771
