import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder079 150 0xb00c00d00000100200000100000100000000100000000000100200300400500600700000000000100200300000100200300400500600700800900000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 15 "" 16384 2333
#last_grid gridOrder079 runOrder079

namespace Order079
def rule := Lift.literal 149 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 124, 125, 126, 134, 135, 136, 138, 139, 141, 143, 146]
def split : Second.Split 10 := ⟨0,7,2,7,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xb00c00d00000100200000100000100000000100000000000100200300400500600700000000000100200300000100200300400500600700800900000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 124, 125, 126, 134, 135, 136, 138, 139, 141, 143, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=149) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 124, 125, 126, 134, 135, 136, 138, 139, 141, 143, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 2333 (start 15) gridOrder079 := runOrder079

theorem grid : Lift.gate 150 13 15 frame split 22023
    (Carrier.stop 150 schedule gridOrder079) = true := by decide +kernel

theorem entered : Lift.Entry rule 22023 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-14,26,27⟩ 149 15 22023
    (Carrier.stop 150 schedule gridOrder079) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22023 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22023 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 124, 125, 126, 134, 135, 136, 138, 139, 141, 143, 146]

theorem transferred : RawEntry witness split 22023 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22023 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22023 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22023) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22023+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22023) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22023 frame ∧
      Highway (fun i => orbit v (22023+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order079
