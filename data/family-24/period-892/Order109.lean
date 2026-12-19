import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder109 154 0xb00c00d00000000000100200300000100200000000100200000100200000000100000100200300000000100200000000000000100000100000100200300400500000100200300400500600700800900a00b00c00d00e00000000000000100000100200000100200000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2342
#last_grid gridOrder109 runOrder109

namespace Order109
def rule := Lift.literal 153 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 93, 94, 95, 110, 116, 118, 120, 121, 122, 123, 126, 127, 131, 133, 134, 137, 140, 141, 144, 148, 149, 150]
def split : Second.Split 10 := ⟨6,8,0,1,0,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xb00c00d00000000000100200300000100200000000100200000100200000000100000100200300000000100200000000000000100000100000100200300400500000100200300400500600700800900a00b00c00d00e00000000000000100000100200000100200000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 93, 94, 95, 110, 116, 118, 120, 121, 122, 123, 126, 127, 131, 133, 134, 137, 140, 141, 144, 148, 149, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 93, 94, 95, 110, 116, 118, 120, 121, 122, 123, 126, 127, 131, 133, 134, 137, 140, 141, 144, 148, 149, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 2342 (start 11) gridOrder109 := runOrder109

theorem grid : Lift.gate 154 13 11 frame split 20245
    (Carrier.stop 154 schedule gridOrder109) = true := by decide +kernel

theorem entered : Lift.Entry rule 20245 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,27,27⟩ 153 11 20245
    (Carrier.stop 154 schedule gridOrder109) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20245 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20245 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 93, 94, 95, 110, 116, 118, 120, 121, 122, 123, 126, 127, 131, 133, 134, 137, 140, 141, 144, 148, 149, 150]

theorem transferred : RawEntry witness split 20245 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20245 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20245 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20245) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20245+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=20245) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20245 frame ∧
      Highway (fun i => orbit v (20245+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order109
