import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder286 145 0xb00c00d00e00f01001101201301400000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400000000100200300000100200000000100200300000000000100000100200000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 2099
#last_grid gridOrder286 runOrder286

namespace Order286
def rule := Lift.literal 144 [10, 22, 34, 46, 58, 69, 70, 73, 76, 78, 79, 80, 84, 85, 88, 92, 93, 98, 110, 122, 134]
def split : Second.Split 10 := ⟨5,0,10,2,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00c00d00e00f01001101201301400000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400000000100200300000100200000000100200300000000000100000100200000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 145 schedule :=
  Lift.checked (k:=144) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 76, 78, 79, 80, 84, 85, 88, 92, 93, 98, 110, 122, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=144) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 76, 78, 79, 80, 84, 85, 88, 92, 93, 98, 110, 122, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 145 schedule 2099 (start 12) gridOrder286 := runOrder286

theorem grid : Lift.gate 145 13 12 frame split 21471
    (Carrier.stop 145 schedule gridOrder286) = true := by decide +kernel

theorem entered : Lift.Entry rule 21471 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,26,31⟩ 144 12 21471
    (Carrier.stop 145 schedule gridOrder286) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21471 ≤ 144 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21471 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 73, 76, 78, 79, 80, 84, 85, 88, 92, 93, 98]

theorem transferred : RawEntry witness split 21471 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21471 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21471 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21471) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21471+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21471) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 144 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21471 frame ∧
      Highway (fun i => orbit v (21471+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=144) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order286
