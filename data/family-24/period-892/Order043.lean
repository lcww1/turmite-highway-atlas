import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder043 178 0xb00c00000100000100000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100000100000000000100000000100000100200300400000000000100000000100000100000100000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 4013
#last_grid gridOrder043 runOrder043

namespace Order043
def rule := Lift.literal 177 [10, 22, 34, 46, 58, 69, 71, 73, 75, 77, 78, 80, 81, 82, 87, 89, 90, 92, 93, 94, 96, 98, 110, 122, 134, 146, 158, 169, 171, 173, 175]
def split : Second.Split 10 := ⟨0,3,10,7,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,14),.north⟩
def schedule := 0xb00c00000100000100000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100000100000000000100000000100000100200300400000000000100000000100000100000100000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[10, 22, 34, 46, 58, 69, 71, 73, 75, 77, 78, 80, 81, 82, 87, 89, 90, 92, 93, 94, 96, 98, 110, 122, 134, 146, 158, 169, 171, 173, 175]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=177) (rs:=[10, 22, 34, 46, 58, 69, 71, 73, 75, 77, 78, 80, 81, 82, 87, 89, 90, 92, 93, 94, 96, 98, 110, 122, 134, 146, 158, 169, 171, 173, 175]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 4013 (start 18) gridOrder043 := runOrder043

theorem grid : Lift.gate 178 13 18 frame split 31069
    (Carrier.stop 178 schedule gridOrder043) = true := by decide +kernel

theorem entered : Lift.Entry rule 31069 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-9,34,25⟩ 177 18 31069
    (Carrier.stop 178 schedule gridOrder043) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31069 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31069 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 71, 73, 75, 77, 78, 80, 81, 82, 87, 89, 90, 92, 93, 94, 96, 98]

theorem transferred : RawEntry witness split 31069 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31069 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31069 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=31069) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31069+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=31069) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31069 frame ∧
      Highway (fun i => orbit v (31069+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order043
