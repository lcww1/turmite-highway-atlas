import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder340 130 0xb00000100200300400500600700000100000000100200000000100000100200000100000000100200000100200300000100200300400000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 2510
#last_grid gridOrder340 runOrder340

namespace Order340
def rule := Lift.literal 129 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 102, 105, 106, 108, 111, 113, 114, 117, 118, 120, 128]
def split : Second.Split 10 := ⟨3,3,10,4,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xb00000100200300400500600700000100000000100200000000100000100200000100000000100200000100200300000100200300400000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 102, 105, 106, 108, 111, 113, 114, 117, 118, 120, 128]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 102, 105, 106, 108, 111, 113, 114, 117, 118, 120, 128]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 2510 (start 21) gridOrder340 := runOrder340

theorem grid : Lift.gate 130 13 21 frame split 21581
    (Carrier.stop 130 schedule gridOrder340) = true := by decide +kernel

theorem entered : Lift.Entry rule 21581 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,32,27⟩ 129 21 21581
    (Carrier.stop 130 schedule gridOrder340) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21581 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21581 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 128 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 102, 105, 106, 108, 111, 113, 114, 117, 118, 120, 128]

theorem transferred : RawEntry witness split 21581 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21581 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21581 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21581) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21581+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=21581) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21581 frame ∧
      Highway (fun i => orbit v (21581+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order340
