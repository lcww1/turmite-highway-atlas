import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder209 101 0xb00c00000100000000000000100200000000000100000100200000100200300000000100200300400000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1181
#last_grid gridOrder209 runOrder209

namespace Order209
def rule := Lift.literal 100 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 78, 79, 83, 86, 88, 89, 90, 93, 94, 95, 96, 98]
def split : Second.Split 10 := ⟨5,7,10,2,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00000100000000000000100200000000000100000100200000100200300000000100200300400000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 101 schedule :=
  Lift.checked (k:=100) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 78, 79, 83, 86, 88, 89, 90, 93, 94, 95, 96, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=100) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 78, 79, 83, 86, 88, 89, 90, 93, 94, 95, 96, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 101 schedule 1181 (start 11) gridOrder209 := runOrder209

theorem grid : Lift.gate 101 13 11 frame split 13371
    (Carrier.stop 101 schedule gridOrder209) = true := by decide +kernel

theorem entered : Lift.Entry rule 13371 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,24⟩ 100 11 13371
    (Carrier.stop 101 schedule gridOrder209) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13371 ≤ 100 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13371 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 98 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 78, 79, 83, 86, 88, 89, 90, 93, 94, 95, 96, 98]

theorem transferred : RawEntry witness split 13371 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13371 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13371 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=13371) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13371+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=13371) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 100 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13371 frame ∧
      Highway (fun i => orbit v (13371+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=100) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order209
