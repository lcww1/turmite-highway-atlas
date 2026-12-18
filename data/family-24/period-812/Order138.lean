import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder138 113 0xa00000000000000000100200300400000100200300400500600000100200000100200300400000100000100200300400000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 3012
#last_grid gridOrder138 runOrder138

namespace Order138
def rule := Lift.literal 112 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 85, 87, 92, 95, 102, 107, 108, 109, 110, 111]
def split : Second.Split 9 := ⟨5,2,1,1,5,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xa00000000000000000100200300400000100200300400500600000100200000100200300400000100000100200300400000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 113 schedule :=
  Lift.checked (k:=112) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 85, 87, 92, 95, 102, 107, 108, 109, 110, 111]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=112) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 85, 87, 92, 95, 102, 107, 108, 109, 110, 111]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 113 schedule 3012 (start 11) gridOrder138 := runOrder138

theorem grid : Lift.gate 113 13 11 frame split 27261
    (Carrier.stop 113 schedule gridOrder138) = true := by decide +kernel

theorem entered : Lift.Entry rule 27261 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,27,36⟩ 112 11 27261
    (Carrier.stop 113 schedule gridOrder138) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27261 ≤ 112 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27261 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 111 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 85, 87, 92, 95, 102, 107, 108, 109, 110, 111]

theorem transferred : RawEntry witness split 27261 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27261 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27261 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27261) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27261+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27261) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 112 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27261 frame ∧
      Highway (fun i => orbit v (27261+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=112) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order138
