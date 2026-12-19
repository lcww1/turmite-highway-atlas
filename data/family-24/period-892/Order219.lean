import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder219 116 0xb00000000100000000100200000000000100200000000100000100200300000000100000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1477
#last_grid gridOrder219 runOrder219

namespace Order219
def rule := Lift.literal 115 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 94, 95, 99, 101, 102, 105, 106, 107, 110, 111, 113, 114]
def split : Second.Split 10 := ⟨2,1,10,5,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000000100000000100200000000000100200000000100000100200300000000100000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 116 schedule :=
  Lift.checked (k:=115) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 94, 95, 99, 101, 102, 105, 106, 107, 110, 111, 113, 114]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=115) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 94, 95, 99, 101, 102, 105, 106, 107, 110, 111, 113, 114]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 116 schedule 1477 (start 11) gridOrder219 := runOrder219

theorem grid : Lift.gate 116 13 11 frame split 15899
    (Carrier.stop 116 schedule gridOrder219) = true := by decide +kernel

theorem entered : Lift.Entry rule 15899 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 115 11 15899
    (Carrier.stop 116 schedule gridOrder219) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15899 ≤ 115 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15899 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 114 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 94, 95, 99, 101, 102, 105, 106, 107, 110, 111, 113, 114]

theorem transferred : RawEntry witness split 15899 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15899 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15899 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15899) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15899+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15899) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 115 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15899 frame ∧
      Highway (fun i => orbit v (15899+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=115) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order219
