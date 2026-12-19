import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder065 141 0xb00c00d00e00f01000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200000100200000100200300400000100000100000100200300400000100000000000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 3011
#last_grid gridOrder065 runOrder065

namespace Order065
def rule := Lift.literal 140 [10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 83, 85, 87, 92, 95, 98, 110, 122, 134]
def split : Second.Split 10 := ⟨0,5,10,7,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00d00e00f01000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200000100200000100200300400000100000100000100200300400000100000000000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 141 schedule :=
  Lift.checked (k:=140) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 83, 85, 87, 92, 95, 98, 110, 122, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=140) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 83, 85, 87, 92, 95, 98, 110, 122, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 141 schedule 3011 (start 12) gridOrder065 := runOrder065

theorem grid : Lift.gate 141 13 12 frame split 29315
    (Carrier.stop 141 schedule gridOrder065) = true := by decide +kernel

theorem entered : Lift.Entry rule 29315 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,30,35⟩ 140 12 29315
    (Carrier.stop 141 schedule gridOrder065) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29315 ≤ 140 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29315 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 83, 85, 87, 92, 95, 98]

theorem transferred : RawEntry witness split 29315 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29315 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29315 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=29315) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29315+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=29315) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 140 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29315 frame ∧
      Highway (fun i => orbit v (29315+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=140) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order065
