import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x743 213 0xe00f01000000100000000100200300400000000000100200300400500600700000100000100200000100000000000000000000100200300400000000100200000100000100200300400000000100200300400500000000100200000100200300000100000100200300000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 12384
#last_grid gridRef15x743 runRef15x743

namespace Ref15x743
def rule := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 156, 162, 163, 168, 170, 173, 174, 179, 180, 181, 182, 183, 184, 186, 189, 191, 199, 200, 201, 206, 207, 209]
def split : Second.Split 13 := ⟨6,6,12,4,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-1),.east⟩
def schedule := 0xe00f01000000100000000100200300400000000000100200300400500600700000100000100200000100000000000000000000100200300400000000100200000100000100200300400000000100200300400500000000100200000100200300000100000100200300000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 156, 162, 163, 168, 170, 173, 174, 179, 180, 181, 182, 183, 184, 186, 189, 191, 199, 200, 201, 206, 207, 209]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 156, 162, 163, 168, 170, 173, 174, 179, 180, 181, 182, 183, 184, 186, 189, 191, 199, 200, 201, 206, 207, 209]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 12384 (start 23) gridRef15x743 := runRef15x743

theorem grid : Lift.gate 213 37 23 frame split 95162
    (Carrier.stop 213 schedule gridRef15x743) = true := by decide +kernel

theorem entered : Lift.Entry rule 95162 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-26,44,47⟩ 212 23 95162
    (Carrier.stop 213 schedule gridRef15x743) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95162 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95162 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 209 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 156, 162, 163, 168, 170, 173, 174, 179, 180, 181, 182, 183, 184, 186, 189, 191, 199, 200, 201, 206, 207, 209]

theorem transferred : RawEntry witness split 95162 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95162 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95162 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=95162) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95162+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=95162) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95162 frame ∧
      Highway (fun i => orbit v (95162+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x743
