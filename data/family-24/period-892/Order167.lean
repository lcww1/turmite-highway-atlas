import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder167 171 0xb00c00000000000100200300000000100200300000100200000000100200300400500000100200000100000100200000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00000100200000100200300000100200300000100200300000100000100000000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 6719
#last_grid gridOrder167 runOrder167

namespace Order167
def rule := Lift.literal 170 [10, 22, 34, 46, 58, 70, 73, 75, 76, 78, 80, 84, 88, 92, 95, 110, 122, 134, 137, 139, 142, 144, 147, 153, 154, 157, 161, 162, 166, 167, 168]
def split : Second.Split 10 := ⟨1,6,2,6,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,21),.west⟩
def schedule := 0xb00c00000000000100200300000000100200300000100200000000100200300400500000100200000100000100200000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00000100200000100200300000100200300000100200300000100000100000000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[10, 22, 34, 46, 58, 70, 73, 75, 76, 78, 80, 84, 88, 92, 95, 110, 122, 134, 137, 139, 142, 144, 147, 153, 154, 157, 161, 162, 166, 167, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=170) (rs:=[10, 22, 34, 46, 58, 70, 73, 75, 76, 78, 80, 84, 88, 92, 95, 110, 122, 134, 137, 139, 142, 144, 147, 153, 154, 157, 161, 162, 166, 167, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 6719 (start 19) gridOrder167 := runOrder167

theorem grid : Lift.gate 171 15 19 frame split 66614
    (Carrier.stop 171 schedule gridOrder167) = true := by decide +kernel

theorem entered : Lift.Entry rule 66614 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-14,48,39⟩ 170 19 66614
    (Carrier.stop 171 schedule gridOrder167) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66614 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66614 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [10, 22, 34, 46, 58, 70, 73, 75, 76, 78, 80, 84, 88, 92, 95, 110, 122, 134, 137, 139, 142, 144, 147, 153, 154, 157, 161, 162, 166, 167, 168]

theorem transferred : RawEntry witness split 66614 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66614 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66614 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=66614) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66614+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=66614) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66614 frame ∧
      Highway (fun i => orbit v (66614+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order167
