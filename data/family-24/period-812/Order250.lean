import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder250 105 0xa00b00c00d00000000000100200300400500600700000000000000000100200300400500600000100000000000100200300400000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1197
#last_grid gridOrder250 runOrder250

namespace Order250
def rule := Lift.literal 104 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 75, 76, 77, 79, 86, 87, 88, 89, 90, 98, 99, 100]
def split : Second.Split 9 := ⟨3,6,9,3,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00d00000000000100200300400500600700000000000000000100200300400500600000100000000000100200300400000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 105 schedule :=
  Lift.checked (k:=104) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 75, 76, 77, 79, 86, 87, 88, 89, 90, 98, 99, 100]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=104) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 75, 76, 77, 79, 86, 87, 88, 89, 90, 98, 99, 100]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 105 schedule 1197 (start 11) gridOrder250 := runOrder250

theorem grid : Lift.gate 105 13 11 frame split 11931
    (Carrier.stop 105 schedule gridOrder250) = true := by decide +kernel

theorem entered : Lift.Entry rule 11931 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,22,24⟩ 104 11 11931
    (Carrier.stop 105 schedule gridOrder250) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 11931 ≤ 104 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 11931 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 100 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 75, 76, 77, 79, 86, 87, 88, 89, 90, 98, 99, 100]

theorem transferred : RawEntry witness split 11931 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 11931 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 11931 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=11931) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (11931+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=11931) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 104 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 11931 frame ∧
      Highway (fun i => orbit v (11931+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=104) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order250
