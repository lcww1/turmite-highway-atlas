import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder057 144 0xb00c00000100200000100200000100000100000100200300400000000000000100200000100200300400500600700800900000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 15 "" 16384 2075
#last_grid gridOrder057 runOrder057

namespace Order057
def rule := Lift.literal 143 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 123, 124, 125, 126, 131, 133, 135, 138, 141]
def split : Second.Split 10 := ⟨0,5,2,7,3,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xb00c00000100200000100200000100000100000100200300400000000000000100200000100200300400500600700800900000100200300400500600700800900a00b00000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 144 schedule :=
  Lift.checked (k:=143) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 123, 124, 125, 126, 131, 133, 135, 138, 141]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=143) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 123, 124, 125, 126, 131, 133, 135, 138, 141]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 144 schedule 2075 (start 15) gridOrder057 := runOrder057

theorem grid : Lift.gate 144 13 15 frame split 20839
    (Carrier.stop 144 schedule gridOrder057) = true := by decide +kernel

theorem entered : Lift.Entry rule 20839 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-14,26,27⟩ 143 15 20839
    (Carrier.stop 144 schedule gridOrder057) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20839 ≤ 143 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20839 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 141 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 110, 120, 123, 124, 125, 126, 131, 133, 135, 138, 141]

theorem transferred : RawEntry witness split 20839 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20839 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20839 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20839) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20839+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20839) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 143 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20839 frame ∧
      Highway (fun i => orbit v (20839+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=143) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order057
