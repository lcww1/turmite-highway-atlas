import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder054 118 0xa00b00c00d00000100200000100200000100200000100000000100000000000100200300000100000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2475
#last_grid gridOrder054 runOrder054

namespace Order054
def rule := Lift.literal 117 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 93, 97, 98, 99, 101, 102, 104, 107, 110, 113]
def split : Second.Split 9 := ⟨0,5,4,6,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xa00b00c00d00000100200000100200000100200000100000000100000000000100200300000100000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 118 schedule :=
  Lift.checked (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 93, 97, 98, 99, 101, 102, 104, 107, 110, 113]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 93, 97, 98, 99, 101, 102, 104, 107, 110, 113]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 118 schedule 2475 (start 13) gridOrder054 := runOrder054

theorem grid : Lift.gate 118 13 13 frame split 22915
    (Carrier.stop 118 schedule gridOrder054) = true := by decide +kernel

theorem entered : Lift.Entry rule 22915 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,24,37⟩ 117 13 22915
    (Carrier.stop 118 schedule gridOrder054) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22915 ≤ 117 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22915 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 113 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 93, 97, 98, 99, 101, 102, 104, 107, 110, 113]

theorem transferred : RawEntry witness split 22915 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22915 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22915 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22915) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22915+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22915) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 117 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22915 frame ∧
      Highway (fun i => orbit v (22915+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=117) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order054
