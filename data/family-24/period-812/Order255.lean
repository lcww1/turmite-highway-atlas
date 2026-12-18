import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder255 138 0xa00000000100000000000000000100000100200000000000000100200300400500000000000000000100200000000000000000000100000100200000000100000100000000000000000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 3620
#last_grid gridOrder255 runOrder255

namespace Order255
def rule := Lift.literal 137 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 95, 97, 98, 101, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 121, 122, 123, 124, 127, 129, 130, 131, 132, 133, 135, 136]
def split : Second.Split 9 := ⟨3,1,5,3,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00000000100000000000000000100000100200000000000000100200300400500000000000000000100200000000000000000000100000100200000000100000100000000000000000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 138 schedule :=
  Lift.checked (k:=137) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 95, 97, 98, 101, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 121, 122, 123, 124, 127, 129, 130, 131, 132, 133, 135, 136]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=137) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 95, 97, 98, 101, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 121, 122, 123, 124, 127, 129, 130, 131, 132, 133, 135, 136]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 138 schedule 3620 (start 12) gridOrder255 := runOrder255

theorem grid : Lift.gate 138 17 12 frame split 25257
    (Carrier.stop 138 schedule gridOrder255) = true := by decide +kernel

theorem entered : Lift.Entry rule 25257 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-19,26,33⟩ 137 12 25257
    (Carrier.stop 138 schedule gridOrder255) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25257 ≤ 137 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25257 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 136 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 90, 91, 92, 93, 95, 97, 98, 101, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 121, 122, 123, 124, 127, 129, 130, 131, 132, 133, 135, 136]

theorem transferred : RawEntry witness split 25257 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25257 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25257 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25257) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25257+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25257) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 137 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25257 frame ∧
      Highway (fun i => orbit v (25257+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=137) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order255
