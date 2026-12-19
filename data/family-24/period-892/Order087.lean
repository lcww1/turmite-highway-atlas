import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder087 108 0xb00c00d00e00f01001101201300000000100000100200000000100200300400000000100000000000000100200300400500600000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1233
#last_grid gridOrder087 runOrder087

namespace Order087
def rule := Lift.literal 107 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 80, 81, 82, 83, 85, 86, 91, 92, 95, 97, 98]
def split : Second.Split 10 := ⟨0,7,10,7,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00c00d00e00f01001101201300000000100000100200000000100200300400000000100000000000000100200300400500600000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 108 schedule :=
  Lift.checked (k:=107) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 80, 81, 82, 83, 85, 86, 91, 92, 95, 97, 98]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=107) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 80, 81, 82, 83, 85, 86, 91, 92, 95, 97, 98]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 108 schedule 1233 (start 11) gridOrder087 := runOrder087

theorem grid : Lift.gate 108 13 11 frame split 14115
    (Carrier.stop 108 schedule gridOrder087) = true := by decide +kernel

theorem entered : Lift.Entry rule 14115 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,23,26⟩ 107 11 14115
    (Carrier.stop 108 schedule gridOrder087) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14115 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14115 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 98 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 80, 81, 82, 83, 85, 86, 91, 92, 95, 97, 98]

theorem transferred : RawEntry witness split 14115 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14115 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14115 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14115) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14115+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14115) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14115 frame ∧
      Highway (fun i => orbit v (14115+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order087
