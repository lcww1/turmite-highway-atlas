import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder021 133 0xb00000000100000100200300400500600700000100000000100000000000100000000000000100200000000000100000100200300000000000100200000000100200300000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 3335
#last_grid gridOrder021 runOrder021

namespace Order021
def rule := Lift.literal 132 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 95, 96, 97, 101, 103, 104, 105, 108, 109, 110, 111, 113, 114, 115, 117, 118, 120, 128, 130, 131]
def split : Second.Split 10 := ⟨0,1,10,7,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xb00000000100000100200300400500600700000100000000100000000000100000000000000100200000000000100000100200300000000000100200000000100200300000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 133 schedule :=
  Lift.checked (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 95, 96, 97, 101, 103, 104, 105, 108, 109, 110, 111, 113, 114, 115, 117, 118, 120, 128, 130, 131]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=132) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 95, 96, 97, 101, 103, 104, 105, 108, 109, 110, 111, 113, 114, 115, 117, 118, 120, 128, 130, 131]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 133 schedule 3335 (start 12) gridOrder021 := runOrder021

theorem grid : Lift.gate 133 13 12 frame split 27967
    (Carrier.stop 133 schedule gridOrder021) = true := by decide +kernel

theorem entered : Lift.Entry rule 27967 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-22,29,30⟩ 132 12 27967
    (Carrier.stop 133 schedule gridOrder021) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27967 ≤ 132 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27967 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 131 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 95, 96, 97, 101, 103, 104, 105, 108, 109, 110, 111, 113, 114, 115, 117, 118, 120, 128, 130, 131]

theorem transferred : RawEntry witness split 27967 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27967 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27967 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=27967) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27967+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=27967) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 132 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27967 frame ∧
      Highway (fun i => orbit v (27967+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=132) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order021
