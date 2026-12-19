import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder018 164 0xb00c00000100000100200300000100200300000100000100000100000000100200000100200000000100000000100200300400500600000000100000100000000100200000100200000100000000100000000000000100200300400500600700800000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 5869
#last_grid gridOrder018 runOrder018

namespace Order018
def rule := Lift.literal 163 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 109, 110, 112, 113, 115, 118, 121, 122, 124, 126, 127, 134, 135, 137, 138, 141, 144, 145, 147, 149, 151, 155, 159, 161]
def split : Second.Split 10 := ⟨0,1,7,7,7,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xb00c00000100000100200300000100200300000100000100000100000000100200000100200000000100000000100200300400500600000000100000100000000100200000100200000100000000100000000000000100200300400500600700800000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 109, 110, 112, 113, 115, 118, 121, 122, 124, 126, 127, 134, 135, 137, 138, 141, 144, 145, 147, 149, 151, 155, 159, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=163) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 109, 110, 112, 113, 115, 118, 121, 122, 124, 126, 127, 134, 135, 137, 138, 141, 144, 145, 147, 149, 151, 155, 159, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 5869 (start 17) gridOrder018 := runOrder018

theorem grid : Lift.gate 164 14 17 frame split 41699
    (Carrier.stop 164 schedule gridOrder018) = true := by decide +kernel

theorem entered : Lift.Entry rule 41699 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,33,34⟩ 163 17 41699
    (Carrier.stop 164 schedule gridOrder018) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41699 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41699 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 107, 108, 109, 110, 112, 113, 115, 118, 121, 122, 124, 126, 127, 134, 135, 137, 138, 141, 144, 145, 147, 149, 151, 155, 159, 161]

theorem transferred : RawEntry witness split 41699 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41699 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41699 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=41699) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41699+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=41699) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41699 frame ∧
      Highway (fun i => orbit v (41699+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order018
