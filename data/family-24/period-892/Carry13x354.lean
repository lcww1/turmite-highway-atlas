import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runCarry13x354 171 0xc00d00000100200000000100200300000100200300400500000100200300400500000100000100000000000100200000000000000100200300000100200000000100000000100200300400500600000100200300400500000000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 5593
#last_grid gridCarry13x354 runCarry13x354

namespace Carry13x354
def rule := Lift.literal 170 [11, 24, 37, 50, 63, 75, 77, 82, 83, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 111, 112, 118, 125, 126, 128, 129, 132, 136, 137, 138, 139, 142, 143, 144, 146, 148, 154, 160, 164, 165, 168]
def split : Second.Split 11 := ⟨4,8,2,4,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-15),.south⟩
def schedule := 0xc00d00000100200000000100200300000100200300400500000100200300400500000100000100000000000100200000000000000100200300000100200000000100000000100200300400500600000100200300400500000000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 111, 112, 118, 125, 126, 128, 129, 132, 136, 137, 138, 139, 142, 143, 144, 146, 148, 154, 160, 164, 165, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=170) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 111, 112, 118, 125, 126, 128, 129, 132, 136, 137, 138, 139, 142, 143, 144, 146, 148, 154, 160, 164, 165, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 5593 (start 19) gridCarry13x354 := runCarry13x354

theorem grid : Lift.gate 171 21 19 frame split 48575
    (Carrier.stop 171 schedule gridCarry13x354) = true := by decide +kernel

theorem entered : Lift.Entry rule 48575 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-24,34,44⟩ 170 19 48575
    (Carrier.stop 171 schedule gridCarry13x354) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48575 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48575 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [11, 24, 37, 50, 63, 75, 77, 82, 83, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 102, 103, 104, 111, 112, 118, 125, 126, 128, 129, 132, 136, 137, 138, 139, 142, 143, 144, 146, 148, 154, 160, 164, 165, 168]

theorem transferred : RawEntry witness split 48575 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48575 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48575 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48575) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48575+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48575) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48575 frame ∧
      Highway (fun i => orbit v (48575+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Carry13x354
