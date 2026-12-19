import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder295 106 0xb00000100000000100000100000100200300400000000100200300000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1375
#last_grid gridOrder295 runOrder295

namespace Order295
def rule := Lift.literal 105 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 97, 99, 101, 102, 104]
def split : Second.Split 10 := ⟨2,8,9,5,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000100000000100000100000100200300400000000100200300000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 106 schedule :=
  Lift.checked (k:=105) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 97, 99, 101, 102, 104]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=105) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 97, 99, 101, 102, 104]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 106 schedule 1375 (start 11) gridOrder295 := runOrder295

theorem grid : Lift.gate 106 14 11 frame split 15623
    (Carrier.stop 106 schedule gridOrder295) = true := by decide +kernel

theorem entered : Lift.Entry rule 15623 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,25,27⟩ 105 11 15623
    (Carrier.stop 106 schedule gridOrder295) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15623 ≤ 105 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15623 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 104 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 91, 92, 97, 99, 101, 102, 104]

theorem transferred : RawEntry witness split 15623 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15623 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15623 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15623) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15623+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=15623) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 105 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15623 frame ∧
      Highway (fun i => orbit v (15623+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=105) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order295
