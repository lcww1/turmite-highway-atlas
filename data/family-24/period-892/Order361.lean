import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder361 120 0xb00c00d00000000000000100200300400500000000100000000000000100000000000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 2367
#last_grid gridOrder361 runOrder361

namespace Order361
def rule := Lift.literal 119 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116]
def split : Second.Split 10 := ⟨4,3,1,3,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00d00000000000000100200300400500000000100000000000000100000000000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 120 schedule :=
  Lift.checked (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 120 schedule 2367 (start 21) gridOrder361 := runOrder361

theorem grid : Lift.gate 120 13 21 frame split 20883
    (Carrier.stop 120 schedule gridOrder361) = true := by decide +kernel

theorem entered : Lift.Entry rule 20883 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,31,28⟩ 119 21 20883
    (Carrier.stop 120 schedule gridOrder361) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20883 ≤ 119 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20883 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 116 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 98, 99, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116]

theorem transferred : RawEntry witness split 20883 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20883 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20883 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20883) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20883+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20883) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 119 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20883 frame ∧
      Highway (fun i => orbit v (20883+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=119) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order361
