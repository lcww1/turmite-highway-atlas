import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder356 145 0xb00c00000100200300000100000000100000000000000100200300400500000100000000000000000000000100000000100000000100000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 4174
#last_grid gridOrder356 runOrder356

namespace Order356
def rule := Lift.literal 144 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122, 124, 130, 131, 132, 133, 135, 136, 138, 142]
def split : Second.Split 10 := ⟨4,3,6,3,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xb00c00000100200300000100000000100000000000000100200300400500000100000000000000000000000100000000100000000100000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 145 schedule :=
  Lift.checked (k:=144) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122, 124, 130, 131, 132, 133, 135, 136, 138, 142]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=144) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122, 124, 130, 131, 132, 133, 135, 136, 138, 142]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 145 schedule 4174 (start 19) gridOrder356 := runOrder356

theorem grid : Lift.gate 145 13 19 frame split 33593
    (Carrier.stop 145 schedule gridOrder356) = true := by decide +kernel

theorem entered : Lift.Entry rule 33593 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,35,34⟩ 144 19 33593
    (Carrier.stop 145 schedule gridOrder356) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33593 ≤ 144 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33593 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 142 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 113, 114, 116, 117, 118, 119, 120, 121, 122, 124, 130, 131, 132, 133, 135, 136, 138, 142]

theorem transferred : RawEntry witness split 33593 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33593 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33593 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33593) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33593+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=33593) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 144 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33593 frame ∧
      Highway (fun i => orbit v (33593+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=144) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order356
