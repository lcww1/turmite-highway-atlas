import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runCarry14x265 182 0xd00e00f00000100000000100000000100200300000100200300400000000100200300400500600700000100200300400500000000100000000100200300400000100000100000000100200300400000000000100200300000100000000100200300400500600700800000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 4572
#last_grid gridCarry14x265 runCarry14x265

namespace Carry14x265
def rule := Lift.literal 181 [12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 92, 93, 94, 95, 99, 100, 101, 103, 104, 107, 108, 110, 111, 120, 121, 123, 127, 128, 129, 134, 135, 137, 139, 144, 145, 147, 148, 154, 162, 163, 168, 172, 173, 175, 176, 178]
def split : Second.Split 12 := ⟨0,8,11,9,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-7),.east⟩
def schedule := 0xd00e00f00000100000000100000000100200300000100200300400000000100200300400500600700000100200300400500000000100000000100200300400000100000100000000100200300400000000000100200300000100000000100200300400500600700800000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 92, 93, 94, 95, 99, 100, 101, 103, 104, 107, 108, 110, 111, 120, 121, 123, 127, 128, 129, 134, 135, 137, 139, 144, 145, 147, 148, 154, 162, 163, 168, 172, 173, 175, 176, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=181) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 92, 93, 94, 95, 99, 100, 101, 103, 104, 107, 108, 110, 111, 120, 121, 123, 127, 128, 129, 134, 135, 137, 139, 144, 145, 147, 148, 154, 162, 163, 168, 172, 173, 175, 176, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 4572 (start 19) gridCarry14x265 := runCarry14x265

theorem grid : Lift.gate 182 22 19 frame split 46650
    (Carrier.stop 182 schedule gridCarry14x265) = true := by decide +kernel

theorem entered : Lift.Entry rule 46650 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,40,35⟩ 181 19 46650
    (Carrier.stop 182 schedule gridCarry14x265) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46650 ≤ 181 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46650 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [12, 26, 40, 54, 68, 81, 82, 83, 86, 88, 92, 93, 94, 95, 99, 100, 101, 103, 104, 107, 108, 110, 111, 120, 121, 123, 127, 128, 129, 134, 135, 137, 139, 144, 145, 147, 148, 154, 162, 163, 168, 172, 173, 175, 176, 178]

theorem transferred : RawEntry witness split 46650 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46650 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46650 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=46650) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46650+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=46650) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 181 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46650 frame ∧
      Highway (fun i => orbit v (46650+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=181) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Carry14x265
