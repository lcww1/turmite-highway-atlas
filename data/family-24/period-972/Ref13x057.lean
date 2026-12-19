import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x057 146 0xc00000100000000000100000100200000000100000100200300000100200000100200000100000100200000100200300400500600700800900a00b00000100000100000000100200000000100000000000100200300000100200300000000000100000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 3310
#last_grid gridRef13x057 runRef13x057

namespace Ref13x057
def rule := Lift.literal 145 [11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 120, 122, 125, 128, 132, 134, 135, 138, 140, 141, 142, 144]
def split : Second.Split 11 := ⟨0,4,9,8,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xc00000100000000000100000100200000000100000100200300000100200000100200000100000100200000100200300400500600700800900a00b00000100000100000000100200000000100000000000100200300000100200300000000000100000100200300000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 120, 122, 125, 128, 132, 134, 135, 138, 140, 141, 142, 144]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=145) (rs:=[11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 120, 122, 125, 128, 132, 134, 135, 138, 140, 141, 142, 144]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 3310 (start 17) gridRef13x057 := runRef13x057

theorem grid : Lift.gate 146 13 17 frame split 27329
    (Carrier.stop 146 schedule gridRef13x057) = true := by decide +kernel

theorem entered : Lift.Entry rule 27329 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-13,26,28⟩ 145 17 27329
    (Carrier.stop 146 schedule gridRef13x057) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27329 ≤ 145 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27329 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 144 [11, 24, 37, 50, 63, 75, 76, 80, 82, 83, 84, 88, 92, 93, 94, 96, 97, 100, 101, 103, 105, 117, 120, 122, 125, 128, 132, 134, 135, 138, 140, 141, 142, 144]

theorem transferred : RawEntry witness split 27329 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27329 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27329 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27329) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27329+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27329) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 145 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27329 frame ∧
      Highway (fun i => orbit v (27329+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=145) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x057
