import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder020 163 0xb00000000000000000100000000000000000100000100000000100200300400500000100000000000000000000000100000100200000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00000100000000100000100200300400500600700000000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 3378
#last_grid gridOrder020 runOrder020

namespace Order020
def rule := Lift.literal 162 [10, 22, 34, 46, 58, 72, 83, 85, 86, 94, 96, 97, 99, 110, 122, 127, 130, 132, 133, 134, 135, 136, 137, 138, 140, 146, 147, 149, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161]
def split : Second.Split 10 := ⟨0,1,9,7,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,19),.north⟩
def schedule := 0xb00000000000000000100000000000000000100000100000000100200300400500000100000000000000000000000100000100200000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00000100000000100000100200300400500600700000000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[10, 22, 34, 46, 58, 72, 83, 85, 86, 94, 96, 97, 99, 110, 122, 127, 130, 132, 133, 134, 135, 136, 137, 138, 140, 146, 147, 149, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=162) (rs:=[10, 22, 34, 46, 58, 72, 83, 85, 86, 94, 96, 97, 99, 110, 122, 127, 130, 132, 133, 134, 135, 136, 137, 138, 140, 146, 147, 149, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 3378 (start 23) gridOrder020 := runOrder020

theorem grid : Lift.gate 163 16 23 frame split 40299
    (Carrier.stop 163 schedule gridOrder020) = true := by decide +kernel

theorem entered : Lift.Entry rule 40299 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-15,37,39⟩ 162 23 40299
    (Carrier.stop 163 schedule gridOrder020) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40299 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40299 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [10, 22, 34, 46, 58, 72, 83, 85, 86, 94, 96, 97, 99, 110, 122, 127, 130, 132, 133, 134, 135, 136, 137, 138, 140, 146, 147, 149, 151, 152, 153, 154, 155, 157, 158, 159, 160, 161]

theorem transferred : RawEntry witness split 40299 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40299 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40299 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40299) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40299+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40299) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40299 frame ∧
      Highway (fun i => orbit v (40299+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order020
