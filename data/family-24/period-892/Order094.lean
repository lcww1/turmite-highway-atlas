import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder094 149 0xb00c00d00000100000100000100200300000000100200300400500600000000100200300000000000100000000100000000100000100200000000100000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 3860
#last_grid gridOrder094 runOrder094

namespace Order094
def rule := Lift.literal 148 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 114, 116, 117, 119, 120, 122, 123, 124, 128, 129, 136, 137, 141, 143, 145]
def split : Second.Split 10 := ⟨0,8,6,7,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00c00d00000100000100000100200300000000100200300400500600000000100200300000000000100000000100000000100000100200000000100000000100200300400500000000000100200300400500000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 149 schedule :=
  Lift.checked (k:=148) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 114, 116, 117, 119, 120, 122, 123, 124, 128, 129, 136, 137, 141, 143, 145]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=148) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 114, 116, 117, 119, 120, 122, 123, 124, 128, 129, 136, 137, 141, 143, 145]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 149 schedule 3860 (start 14) gridOrder094 := runOrder094

theorem grid : Lift.gate 149 18 14 frame split 32273
    (Carrier.stop 149 schedule gridOrder094) = true := by decide +kernel

theorem entered : Lift.Entry rule 32273 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-22,33,34⟩ 148 14 32273
    (Carrier.stop 149 schedule gridOrder094) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32273 ≤ 148 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32273 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 145 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 99, 100, 101, 107, 108, 110, 111, 114, 116, 117, 119, 120, 122, 123, 124, 128, 129, 136, 137, 141, 143, 145]

theorem transferred : RawEntry witness split 32273 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32273 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32273 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32273) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32273+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32273) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 148 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32273 frame ∧
      Highway (fun i => orbit v (32273+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=148) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order094
