import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder022 143 0xb00c00d00e00000100000100200300000000000100200000100200300400000100000000100000100200300400500600000100200300400500600700800900a00b00c00d00e00f01000000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1619
#last_grid gridOrder022 runOrder022

namespace Order022
def rule := Lift.literal 142 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 110, 117, 119, 120, 122, 127, 130, 131, 132, 136, 138]
def split : Second.Split 10 := ⟨7,6,10,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00c00d00e00000100000100200300000000000100200000100200300400000100000000100000100200300400500600000100200300400500600700800900a00b00c00d00e00f01000000100200300400000100200300000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 143 schedule :=
  Lift.checked (k:=142) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 110, 117, 119, 120, 122, 127, 130, 131, 132, 136, 138]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=142) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 110, 117, 119, 120, 122, 127, 130, 131, 132, 136, 138]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 143 schedule 1619 (start 11) gridOrder022 := runOrder022

theorem grid : Lift.gate 143 13 11 frame split 16943
    (Carrier.stop 143 schedule gridOrder022) = true := by decide +kernel

theorem entered : Lift.Entry rule 16943 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,25,26⟩ 142 11 16943
    (Carrier.stop 143 schedule gridOrder022) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16943 ≤ 142 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16943 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 138 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 88, 93, 110, 117, 119, 120, 122, 127, 130, 131, 132, 136, 138]

theorem transferred : RawEntry witness split 16943 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16943 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16943 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=16943) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16943+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=16943) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 142 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16943 frame ∧
      Highway (fun i => orbit v (16943+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=142) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order022
