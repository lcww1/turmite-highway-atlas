import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder285 120 0xb00000100000000100200300400000100200300400500600700800900a00b00000000100200300000000100200300400000100000100000000100200300000000100200300400500000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1295
#last_grid gridOrder285 runOrder285

namespace Order285
def rule := Lift.literal 119 [10, 22, 34, 46, 58, 69, 70, 71, 77, 78, 82, 83, 85, 87, 92, 93, 97, 98, 110, 115, 116, 118]
def split : Second.Split 10 := ⟨2,7,10,5,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000100000000100200300400000100200300400500600700800900a00b00000000100200300000000100200300400000100000100000000100200300000000100200300400500000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 120 schedule :=
  Lift.checked (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 77, 78, 82, 83, 85, 87, 92, 93, 97, 98, 110, 115, 116, 118]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=119) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 77, 78, 82, 83, 85, 87, 92, 93, 97, 98, 110, 115, 116, 118]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 120 schedule 1295 (start 11) gridOrder285 := runOrder285

theorem grid : Lift.gate 120 13 11 frame split 14271
    (Carrier.stop 120 schedule gridOrder285) = true := by decide +kernel

theorem entered : Lift.Entry rule 14271 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,24,24⟩ 119 11 14271
    (Carrier.stop 120 schedule gridOrder285) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14271 ≤ 119 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14271 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 118 [10, 22, 34, 46, 58, 69, 70, 71, 77, 78, 82, 83, 85, 87, 92, 93, 97, 98, 110, 115, 116, 118]

theorem transferred : RawEntry witness split 14271 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14271 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14271 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14271) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14271+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14271) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 119 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14271 frame ∧
      Highway (fun i => orbit v (14271+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=119) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order285
