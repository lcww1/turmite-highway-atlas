import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder003 140 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100000100200000000000100000100200000000100000000000100200300400000000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 24 "" 16384 4724
#last_grid gridOrder003 runOrder003

namespace Order003
def rule := Lift.literal 139 [9, 20, 31, 42, 53, 65, 69, 70, 75, 76, 77, 79, 80, 83, 85, 86, 87, 90, 92, 103, 114, 125, 136]
def split : Second.Split 9 := ⟨0,0,3,6,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(6,23),.north⟩
def schedule := 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100000100200000000000100000100200000000100000000000100200300400000000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 140 schedule :=
  Lift.checked (k:=139) (rs:=[9, 20, 31, 42, 53, 65, 69, 70, 75, 76, 77, 79, 80, 83, 85, 86, 87, 90, 92, 103, 114, 125, 136]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=139) (rs:=[9, 20, 31, 42, 53, 65, 69, 70, 75, 76, 77, 79, 80, 83, 85, 86, 87, 90, 92, 103, 114, 125, 136]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 140 schedule 4724 (start 24) gridOrder003 := runOrder003

theorem grid : Lift.gate 140 13 24 frame split 44331
    (Carrier.stop 140 schedule gridOrder003) = true := by decide +kernel

theorem entered : Lift.Entry rule 44331 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-18,35,43⟩ 139 24 44331
    (Carrier.stop 140 schedule gridOrder003) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44331 ≤ 139 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44331 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 65, 69, 70, 75, 76, 77, 79, 80, 83, 85, 86, 87, 90, 92]

theorem transferred : RawEntry witness split 44331 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44331 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44331 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=44331) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44331+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=44331) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 139 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44331 frame ∧
      Highway (fun i => orbit v (44331+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=139) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order003
