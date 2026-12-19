import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runCarry14x231 200 0xd00000000000100200000100200000000000000100200000100200300000000100000000000000100000000100200000000000100000100200000000000000000100000100000100200000100000100200300400000100000000100200000000100200000100200300400000100000000000000100200300000000100200000100200300400500600700800900000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1739
#last_grid gridCarry14x231 runCarry14x231

namespace Carry14x231
def rule := Lift.literal 199 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 115, 118, 119, 123, 124, 125, 126, 128, 133, 136, 137, 140, 141, 143, 148, 150, 153, 155, 157, 158, 159, 160, 161, 164, 166, 167, 168, 171, 172, 174, 175, 176, 177, 179, 180, 184, 187, 188, 189, 190, 193, 196, 197, 198]
def split : Second.Split 12 := ⟨0,0,12,9,10,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000000000100200000100200000000000000100200000100200300000000100000000000000100000000100200000000000100000100200000000000000000100000100000100200000100000100200300400000100000000100200000000100200000100200300400000100000000000000100200300000000100200000100200300400500600700800900000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 115, 118, 119, 123, 124, 125, 126, 128, 133, 136, 137, 140, 141, 143, 148, 150, 153, 155, 157, 158, 159, 160, 161, 164, 166, 167, 168, 171, 172, 174, 175, 176, 177, 179, 180, 184, 187, 188, 189, 190, 193, 196, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=199) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 115, 118, 119, 123, 124, 125, 126, 128, 133, 136, 137, 140, 141, 143, 148, 150, 153, 155, 157, 158, 159, 160, 161, 164, 166, 167, 168, 171, 172, 174, 175, 176, 177, 179, 180, 184, 187, 188, 189, 190, 193, 196, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 1739 (start 11) gridCarry14x231 := runCarry14x231

theorem grid : Lift.gate 200 13 11 frame split 18287
    (Carrier.stop 200 schedule gridCarry14x231) = true := by decide +kernel

theorem entered : Lift.Entry rule 18287 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,22,24⟩ 199 11 18287
    (Carrier.stop 200 schedule gridCarry14x231) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18287 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18287 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 91, 92, 94, 96, 100, 105, 115, 118, 119, 123, 124, 125, 126, 128, 133, 136, 137, 140, 141, 143, 148, 150, 153, 155, 157, 158, 159, 160, 161, 164, 166, 167, 168, 171, 172, 174, 175, 176, 177, 179, 180, 184, 187, 188, 189, 190, 193, 196, 197, 198]

theorem transferred : RawEntry witness split 18287 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18287 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18287 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=18287) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18287+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=18287) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18287 frame ∧
      Highway (fun i => orbit v (18287+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Carry14x231
