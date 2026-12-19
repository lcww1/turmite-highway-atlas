import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runCarry13x47 182 0xc00000100000100000100000100000000000000000000100000100000000000000000000000000100000000100200300400000100000000000100200000000100000000100200000000000000100200300000100000000100200000100200000100200000000000000100200300400500600700800000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 28 "" 16384 16182
#last_grid gridCarry13x47 runCarry13x47

namespace Carry13x47
def rule := Lift.literal 181 [11, 24, 37, 50, 63, 75, 77, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 95, 96, 97, 99, 100, 101, 103, 112, 113, 114, 115, 118, 121, 124, 125, 127, 131, 132, 133, 134, 137, 138, 140, 141, 144, 145, 146, 148, 153, 154, 156, 157, 158, 159, 160, 161, 162, 163, 165, 167, 168, 169, 170, 171, 172, 174, 176, 178, 180]
def split : Second.Split 11 := ⟨6,1,10,2,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-16),.south⟩
def schedule := 0xc00000100000100000100000100000000000000000000100000100000000000000000000000000100000000100200300400000100000000000100200000000100000000100200000000000000100200300000100000000100200000100200000100200000000000000100200300400500600700800000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[11, 24, 37, 50, 63, 75, 77, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 95, 96, 97, 99, 100, 101, 103, 112, 113, 114, 115, 118, 121, 124, 125, 127, 131, 132, 133, 134, 137, 138, 140, 141, 144, 145, 146, 148, 153, 154, 156, 157, 158, 159, 160, 161, 162, 163, 165, 167, 168, 169, 170, 171, 172, 174, 176, 178, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=181) (rs:=[11, 24, 37, 50, 63, 75, 77, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 95, 96, 97, 99, 100, 101, 103, 112, 113, 114, 115, 118, 121, 124, 125, 127, 131, 132, 133, 134, 137, 138, 140, 141, 144, 145, 146, 148, 153, 154, 156, 157, 158, 159, 160, 161, 162, 163, 165, 167, 168, 169, 170, 171, 172, 174, 176, 178, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 16182 (start 28) gridCarry13x47 := runCarry13x47

theorem grid : Lift.gate 182 16 28 frame split 100521
    (Carrier.stop 182 schedule gridCarry13x47) = true := by decide +kernel

theorem entered : Lift.Entry rule 100521 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-20,55,43⟩ 181 28 100521
    (Carrier.stop 182 schedule gridCarry13x47) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100521 ≤ 181 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100521 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [11, 24, 37, 50, 63, 75, 77, 80, 81, 82, 84, 86, 87, 88, 89, 90, 91, 95, 96, 97, 99, 100, 101, 103, 112, 113, 114, 115, 118, 121, 124, 125, 127, 131, 132, 133, 134, 137, 138, 140, 141, 144, 145, 146, 148, 153, 154, 156, 157, 158, 159, 160, 161, 162, 163, 165, 167, 168, 169, 170, 171, 172, 174, 176, 178, 180]

theorem transferred : RawEntry witness split 100521 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100521 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100521 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=100521) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100521+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=100521) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 181 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100521 frame ∧
      Highway (fun i => orbit v (100521+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=181) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Carry13x47
