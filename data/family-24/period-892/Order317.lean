import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder317 135 0xb00000100200000000000000100000100200000100000000000000100200300000000000100000000000100000000000100000100000000100200300400000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 3423
#last_grid gridOrder317 runOrder317

namespace Order317
def rule := Lift.literal 134 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 104, 105, 107, 108, 109, 111, 112, 113, 117, 118, 119, 120, 122, 125, 127, 128, 129, 130, 133]
def split : Second.Split 10 := ⟨4,7,1,3,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000100200000000000000100000100200000100000000000000100200300000000000100000000000100000000000100000100000000100200300400000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 135 schedule :=
  Lift.checked (k:=134) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 104, 105, 107, 108, 109, 111, 112, 113, 117, 118, 119, 120, 122, 125, 127, 128, 129, 130, 133]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=134) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 104, 105, 107, 108, 109, 111, 112, 113, 117, 118, 119, 120, 122, 125, 127, 128, 129, 130, 133]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 135 schedule 3423 (start 14) gridOrder317 := runOrder317

theorem grid : Lift.gate 135 13 14 frame split 24435
    (Carrier.stop 135 schedule gridOrder317) = true := by decide +kernel

theorem entered : Lift.Entry rule 24435 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-16,26,29⟩ 134 14 24435
    (Carrier.stop 135 schedule gridOrder317) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24435 ≤ 134 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24435 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 133 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 98, 99, 101, 103, 104, 105, 107, 108, 109, 111, 112, 113, 117, 118, 119, 120, 122, 125, 127, 128, 129, 130, 133]

theorem transferred : RawEntry witness split 24435 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24435 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24435 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24435) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24435+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24435) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 134 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24435 frame ∧
      Highway (fun i => orbit v (24435+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=134) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order317
