import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder284 105 0xb00000100000000100000000000100000100000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1217
#last_grid gridOrder284 runOrder284

namespace Order284
def rule := Lift.literal 104 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 94, 96, 97, 98, 100, 101, 103]
def split : Second.Split 10 := ⟨2,7,9,5,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000100000000100000000000100000100000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 105 schedule :=
  Lift.checked (k:=104) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 94, 96, 97, 98, 100, 101, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=104) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 94, 96, 97, 98, 100, 101, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 105 schedule 1217 (start 11) gridOrder284 := runOrder284

theorem grid : Lift.gate 105 13 11 frame split 13867
    (Carrier.stop 105 schedule gridOrder284) = true := by decide +kernel

theorem entered : Lift.Entry rule 13867 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 104 11 13867
    (Carrier.stop 105 schedule gridOrder284) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13867 ≤ 104 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13867 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 103 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 94, 96, 97, 98, 100, 101, 103]

theorem transferred : RawEntry witness split 13867 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13867 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13867 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=13867) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13867+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=13867) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 104 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13867 frame ∧
      Highway (fun i => orbit v (13867+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=104) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order284
