import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder136 163 0xb00c00000100200000100000000100000000000000000100200000100000000000100000100200300400000100200300400500000000000000000000100200000000100200300000100000100000100200300400000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 28 "" 16384 7312
#last_grid gridOrder136 runOrder136

namespace Order136
def rule := Lift.literal 162 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 141, 142, 143, 145, 148, 149, 150, 151, 152, 154, 155, 157, 160]
def split : Second.Split 10 := ⟨6,5,6,1,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00c00000100200000100000000100000000000000000100200000100000000000100000100200300400000100200300400500000000000000000000100200000000100200300000100000100000100200300400000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 141, 142, 143, 145, 148, 149, 150, 151, 152, 154, 155, 157, 160]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=162) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 141, 142, 143, 145, 148, 149, 150, 151, 152, 154, 155, 157, 160]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 7312 (start 28) gridOrder136 := runOrder136

theorem grid : Lift.gate 163 15 28 frame split 60721
    (Carrier.stop 163 schedule gridOrder136) = true := by decide +kernel

theorem entered : Lift.Entry rule 60721 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-19,44,45⟩ 162 28 60721
    (Carrier.stop 163 schedule gridOrder136) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60721 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60721 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 160 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 111, 113, 115, 119, 120, 123, 124, 125, 126, 127, 128, 134, 139, 141, 142, 143, 145, 148, 149, 150, 151, 152, 154, 155, 157, 160]

theorem transferred : RawEntry witness split 60721 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60721 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60721 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=60721) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60721+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=60721) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60721 frame ∧
      Highway (fun i => orbit v (60721+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order136
