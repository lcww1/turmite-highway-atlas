import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder031 136 0xb00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100200300400000100200000100200300000100200300400000000000000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 2365
#last_grid gridOrder031 runOrder031

namespace Order031
def rule := Lift.literal 135 [10, 22, 34, 46, 58, 69, 70, 72, 74, 75, 76, 77, 78, 79, 84, 88, 91, 96, 97, 98, 110, 122, 134]
def split : Second.Split 10 := ⟨0,2,9,7,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-11),.west⟩
def schedule := 0xb00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100200300400000100200000100200300000100200300400000000000000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 75, 76, 77, 78, 79, 84, 88, 91, 96, 97, 98, 110, 122, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=135) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 75, 76, 77, 78, 79, 84, 88, 91, 96, 97, 98, 110, 122, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 2365 (start 18) gridOrder031 := runOrder031

theorem grid : Lift.gate 136 33 18 frame split 26726
    (Carrier.stop 136 schedule gridOrder031) = true := by decide +kernel

theorem entered : Lift.Entry rule 26726 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-28,30,39⟩ 135 18 26726
    (Carrier.stop 136 schedule gridOrder031) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26726 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26726 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 72, 74, 75, 76, 77, 78, 79, 84, 88, 91, 96, 97, 98]

theorem transferred : RawEntry witness split 26726 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26726 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26726 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26726) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26726+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26726) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26726 frame ∧
      Highway (fun i => orbit v (26726+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order031
