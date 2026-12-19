import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder350 130 0xb00000000100000100200300400500000100200000000000000000100000000000000100000100000100000100000000100200300400000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 2314
#last_grid gridOrder350 runOrder350

namespace Order350
def rule := Lift.literal 129 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 119, 125, 127, 128]
def split : Second.Split 10 := ⟨3,4,9,4,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xb00000000100000100200300400500000100200000000000000000100000000000000100000100000100000100000000100200300400000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 119, 125, 127, 128]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 119, 125, 127, 128]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 2314 (start 12) gridOrder350 := runOrder350

theorem grid : Lift.gate 130 13 12 frame split 18277
    (Carrier.stop 130 schedule gridOrder350) = true := by decide +kernel

theorem entered : Lift.Entry rule 18277 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,22,27⟩ 129 12 18277
    (Carrier.stop 130 schedule gridOrder350) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18277 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18277 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 128 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116, 119, 125, 127, 128]

theorem transferred : RawEntry witness split 18277 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18277 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18277 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18277) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18277+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=18277) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18277 frame ∧
      Highway (fun i => orbit v (18277+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order350
