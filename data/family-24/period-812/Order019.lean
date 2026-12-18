import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder019 116 0xa00000100000000100200300000000100000000000100000100200300000100200300400500000100200000100000000100200300000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 2339
#last_grid gridOrder019 runOrder019

namespace Order019
def rule := Lift.literal 115 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 87, 90, 96, 100, 102, 103, 104, 106, 107, 111, 112, 114]
def split : Second.Split 9 := ⟨0,1,9,6,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xa00000100000000100200300000000100000000000100000100200300000100200300400500000100200000100000000100200300000000100000000100200300400500600700000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 116 schedule :=
  Lift.checked (k:=115) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 87, 90, 96, 100, 102, 103, 104, 106, 107, 111, 112, 114]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=115) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 87, 90, 96, 100, 102, 103, 104, 106, 107, 111, 112, 114]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 116 schedule 2339 (start 15) gridOrder019 := runOrder019

theorem grid : Lift.gate 116 13 15 frame split 22447
    (Carrier.stop 116 schedule gridOrder019) = true := by decide +kernel

theorem entered : Lift.Entry rule 22447 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-20,29,35⟩ 115 15 22447
    (Carrier.stop 116 schedule gridOrder019) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22447 ≤ 115 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22447 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 114 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 76, 77, 79, 80, 84, 85, 87, 90, 96, 100, 102, 103, 104, 106, 107, 111, 112, 114]

theorem transferred : RawEntry witness split 22447 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22447 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22447 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22447) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22447+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22447) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 115 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22447 frame ∧
      Highway (fun i => orbit v (22447+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=115) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order019
