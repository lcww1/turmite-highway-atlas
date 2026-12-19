import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder369 128 0xb00000100000000000100000000100000000100000100200000000100000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 1832
#last_grid gridOrder369 runOrder369

namespace Order369
def rule := Lift.literal 127 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 114, 116, 117, 119, 120, 122, 123, 124, 126]
def split : Second.Split 10 := ⟨3,6,6,4,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xb00000100000000000100000000100000000100000100200000000100000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 128 schedule :=
  Lift.checked (k:=127) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 114, 116, 117, 119, 120, 122, 123, 124, 126]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=127) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 114, 116, 117, 119, 120, 122, 123, 124, 126]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 128 schedule 1832 (start 12) gridOrder369 := runOrder369

theorem grid : Lift.gate 128 13 12 frame split 16729
    (Carrier.stop 128 schedule gridOrder369) = true := by decide +kernel

theorem entered : Lift.Entry rule 16729 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,22,27⟩ 127 12 16729
    (Carrier.stop 128 schedule gridOrder369) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16729 ≤ 127 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16729 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 126 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 114, 116, 117, 119, 120, 122, 123, 124, 126]

theorem transferred : RawEntry witness split 16729 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16729 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16729 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=16729) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16729+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=16729) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 127 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16729 frame ∧
      Highway (fun i => orbit v (16729+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=127) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order369
