import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder075 106 0xb00c00d00e00000000100200000000000000100000000100200300000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1449
#last_grid gridOrder075 runOrder075

namespace Order075
def rule := Lift.literal 105 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 94, 95, 96, 97, 100, 101]
def split : Second.Split 10 := ⟨0,6,9,7,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00c00d00e00000000100200000000000000100000000100200300000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 106 schedule :=
  Lift.checked (k:=105) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 94, 95, 96, 97, 100, 101]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=105) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 94, 95, 96, 97, 100, 101]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 106 schedule 1449 (start 11) gridOrder075 := runOrder075

theorem grid : Lift.gate 106 13 11 frame split 16215
    (Carrier.stop 106 schedule gridOrder075) = true := by decide +kernel

theorem entered : Lift.Entry rule 16215 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,25,28⟩ 105 11 16215
    (Carrier.stop 106 schedule gridOrder075) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16215 ≤ 105 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16215 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 101 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 94, 95, 96, 97, 100, 101]

theorem transferred : RawEntry witness split 16215 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16215 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16215 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=16215) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16215+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=16215) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 105 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16215 frame ∧
      Highway (fun i => orbit v (16215+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=105) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order075
