import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder196 165 0xb00c00000100000100000000100000000100200300400000100200000100000100200000000100200000100200000000000000000000000100200000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2752
#last_grid gridOrder196 runOrder196

namespace Order196
def rule := Lift.literal 164 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 128, 129, 130, 131, 132, 133, 134, 137, 140, 141, 144, 146, 149, 154, 155, 157, 158, 160, 162]
def split : Second.Split 10 := ⟨6,0,1,1,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xb00c00000100000100000000100000000100200300400000100200000100000100200000000100200000100200000000000000000000000100200000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 128, 129, 130, 131, 132, 133, 134, 137, 140, 141, 144, 146, 149, 154, 155, 157, 158, 160, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=164) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 128, 129, 130, 131, 132, 133, 134, 137, 140, 141, 144, 146, 149, 154, 155, 157, 158, 160, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 2752 (start 11) gridOrder196 := runOrder196

theorem grid : Lift.gate 165 18 11 frame split 25966
    (Carrier.stop 165 schedule gridOrder196) = true := by decide +kernel

theorem entered : Lift.Entry rule 25966 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,30,31⟩ 164 11 25966
    (Carrier.stop 165 schedule gridOrder196) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25966 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25966 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 128, 129, 130, 131, 132, 133, 134, 137, 140, 141, 144, 146, 149, 154, 155, 157, 158, 160, 162]

theorem transferred : RawEntry witness split 25966 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25966 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25966 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25966) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25966+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=25966) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25966 frame ∧
      Highway (fun i => orbit v (25966+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order196
