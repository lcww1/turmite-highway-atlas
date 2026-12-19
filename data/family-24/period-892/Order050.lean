import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder050 154 0xb00c00d00000100200300400500600000100000100200000000000100000000100200000100200000000100000100200300400000100000000100200000100200000100000100200300400500600000000100000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 25 "" 16384 4876
#last_grid gridOrder050 runOrder050

namespace Order050
def rule := Lift.literal 153 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 100, 101, 108, 110, 113, 116, 117, 119, 124, 126, 127, 130, 133, 134, 136, 137, 138, 141, 143, 150]
def split : Second.Split 10 := ⟨0,4,6,7,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00c00d00000100200300400500600000100000100200000000000100000000100200000100200000000100000100200300400000100000000100200000100200000100000100200300400500600000000100000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 100, 101, 108, 110, 113, 116, 117, 119, 124, 126, 127, 130, 133, 134, 136, 137, 138, 141, 143, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 100, 101, 108, 110, 113, 116, 117, 119, 124, 126, 127, 130, 133, 134, 136, 137, 138, 141, 143, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 4876 (start 25) gridOrder050 := runOrder050

theorem grid : Lift.gate 154 14 25 frame split 40441
    (Carrier.stop 154 schedule gridOrder050) = true := by decide +kernel

theorem entered : Lift.Entry rule 40441 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-18,35,41⟩ 153 25 40441
    (Carrier.stop 154 schedule gridOrder050) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40441 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40441 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 100, 101, 108, 110, 113, 116, 117, 119, 124, 126, 127, 130, 133, 134, 136, 137, 138, 141, 143, 150]

theorem transferred : RawEntry witness split 40441 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40441 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40441 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40441) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40441+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40441) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40441 frame ∧
      Highway (fun i => orbit v (40441+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order050
