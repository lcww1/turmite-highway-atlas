import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder067 163 0xb00000000000000000000000000000100000100000100000100200000000100000000100200000000100200000000100000100000100200300400000100000100000100200300400500600700800000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2155
#last_grid gridOrder067 runOrder067

namespace Order067
def rule := Lift.literal 162 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 119, 121, 123, 128, 130, 132, 133, 136, 137, 140, 141, 143, 144, 147, 149, 151, 153, 154, 155, 156, 157, 158, 159, 160, 161]
def split : Second.Split 10 := ⟨7,2,9,0,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xb00000000000000000000000000000100000100000100000100200000000100000000100200000000100200000000100000100000100200300400000100000100000100200300400500600700800000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 119, 121, 123, 128, 130, 132, 133, 136, 137, 140, 141, 143, 144, 147, 149, 151, 153, 154, 155, 156, 157, 158, 159, 160, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=162) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 119, 121, 123, 128, 130, 132, 133, 136, 137, 140, 141, 143, 144, 147, 149, 151, 153, 154, 155, 156, 157, 158, 159, 160, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 2155 (start 11) gridOrder067 := runOrder067

theorem grid : Lift.gate 163 19 11 frame split 23168
    (Carrier.stop 163 schedule gridOrder067) = true := by decide +kernel

theorem entered : Lift.Entry rule 23168 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,29,30⟩ 162 11 23168
    (Carrier.stop 163 schedule gridOrder067) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23168 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23168 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 119, 121, 123, 128, 130, 132, 133, 136, 137, 140, 141, 143, 144, 147, 149, 151, 153, 154, 155, 156, 157, 158, 159, 160, 161]

theorem transferred : RawEntry witness split 23168 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23168 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23168 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23168) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23168+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23168) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23168 frame ∧
      Highway (fun i => orbit v (23168+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order067
