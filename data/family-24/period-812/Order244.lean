import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder244 113 0xa00b00000100200000000100200000100000100200000100000000000000100200300400500600700000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 1486
#last_grid gridOrder244 runOrder244

namespace Order244
def rule := Lift.literal 112 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 93, 94, 95, 96, 98, 101, 103, 106, 107, 110]
def split : Second.Split 9 := ⟨3,7,5,3,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00000100200000000100200000100000100200000100000000000000100200300400500600700000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 113 schedule :=
  Lift.checked (k:=112) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 93, 94, 95, 96, 98, 101, 103, 106, 107, 110]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=112) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 93, 94, 95, 96, 98, 101, 103, 106, 107, 110]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 113 schedule 1486 (start 12) gridOrder244 := runOrder244

theorem grid : Lift.gate 113 13 12 frame split 12913
    (Carrier.stop 113 schedule gridOrder244) = true := by decide +kernel

theorem entered : Lift.Entry rule 12913 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,21,24⟩ 112 12 12913
    (Carrier.stop 113 schedule gridOrder244) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12913 ≤ 112 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 12913 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 110 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 93, 94, 95, 96, 98, 101, 103, 106, 107, 110]

theorem transferred : RawEntry witness split 12913 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 12913 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 12913 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12913) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (12913+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12913) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 112 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12913 frame ∧
      Highway (fun i => orbit v (12913+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=112) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order244
