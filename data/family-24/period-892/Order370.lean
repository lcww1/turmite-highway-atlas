import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder370 166 0xb00c00d00e00f01001100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400000000100200300000000000100200300400500000000000000100000100000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 30 "" 16384 7492
#last_grid gridOrder370 runOrder370

namespace Order370
def rule := Lift.literal 165 [10, 22, 34, 46, 58, 69, 70, 74, 76, 78, 79, 80, 81, 87, 88, 89, 93, 94, 99, 110, 122, 134, 146, 158]
def split : Second.Split 10 := ⟨3,6,7,4,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,-10),.south⟩
def schedule := 0xb00c00d00e00f01001100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400000000100200300000000000100200300400500000000000000100000100000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 76, 78, 79, 80, 81, 87, 88, 89, 93, 94, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=165) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 76, 78, 79, 80, 81, 87, 88, 89, 93, 94, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 7492 (start 30) gridOrder370 := runOrder370

theorem grid : Lift.gate 166 35 30 frame split 71701
    (Carrier.stop 166 schedule gridOrder370) = true := by decide +kernel

theorem entered : Lift.Entry rule 71701 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-33,47,56⟩ 165 30 71701
    (Carrier.stop 166 schedule gridOrder370) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71701 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71701 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 74, 76, 78, 79, 80, 81, 87, 88, 89, 93, 94, 99]

theorem transferred : RawEntry witness split 71701 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71701 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71701 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=71701) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71701+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=71701) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71701 frame ∧
      Highway (fun i => orbit v (71701+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order370
