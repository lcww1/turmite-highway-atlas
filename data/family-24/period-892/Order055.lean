import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder055 114 0xb00000100200000000100200300400500600700800900000000100000000100200000100000100000000100000100200300000000000100200300000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 2257
#last_grid gridOrder055 runOrder055

namespace Order055
def rule := Lift.literal 113 [10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 108, 109, 112]
def split : Second.Split 10 := ⟨7,3,10,0,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00000100200000000100200300400500600700800900000000100000000100200000100000100000000100000100200300000000000100200300000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 114 schedule :=
  Lift.checked (k:=113) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 108, 109, 112]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=113) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 108, 109, 112]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 114 schedule 2257 (start 14) gridOrder055 := runOrder055

theorem grid : Lift.gate 114 14 14 frame split 22915
    (Carrier.stop 114 schedule gridOrder055) = true := by decide +kernel

theorem entered : Lift.Entry rule 22915 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,27,29⟩ 113 14 22915
    (Carrier.stop 114 schedule gridOrder055) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22915 ≤ 113 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22915 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 112 [10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 108, 109, 112]

theorem transferred : RawEntry witness split 22915 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22915 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22915 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22915) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22915+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22915) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 113 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22915 frame ∧
      Highway (fun i => orbit v (22915+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=113) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order055
