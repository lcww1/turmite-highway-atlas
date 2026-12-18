import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder004 114 0xa00b00000000000000100200300000100200300000100200300400500600700800900000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 16 "" 16384 2182
#last_grid gridOrder004 runOrder004

namespace Order004
def rule := Lift.literal 113 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 100, 104, 108, 109, 110, 111]
def split : Second.Split 9 := ⟨6,7,5,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00000000000000100200300000100200300000100200300400500600700800900000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 114 schedule :=
  Lift.checked (k:=113) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 100, 104, 108, 109, 110, 111]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=113) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 100, 104, 108, 109, 110, 111]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 114 schedule 2182 (start 16) gridOrder004 := runOrder004

theorem grid : Lift.gate 114 13 16 frame split 18197
    (Carrier.stop 114 schedule gridOrder004) = true := by decide +kernel

theorem entered : Lift.Entry rule 18197 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-15,26,28⟩ 113 16 18197
    (Carrier.stop 114 schedule gridOrder004) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18197 ≤ 113 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18197 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 111 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 100, 104, 108, 109, 110, 111]

theorem transferred : RawEntry witness split 18197 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18197 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18197 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18197) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18197+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18197) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 113 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18197 frame ∧
      Highway (fun i => orbit v (18197+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=113) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order004
