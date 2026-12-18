import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder052 123 0xa00000100200300400000100000000000000100000100200000000100200000000000000000000100000000100200300400500600700800900a00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 2165
#last_grid gridOrder052 runOrder052

namespace Order052
def rule := Lift.literal 122 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 95, 97, 98, 99, 100, 101, 102, 105, 106, 109, 111, 112, 113, 114, 116, 121]
def split : Second.Split 9 := ⟨0,5,2,6,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00000100200300400000100000000000000100000100200000000100200000000000000000000100000000100200300400500600700800900a00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 123 schedule :=
  Lift.checked (k:=122) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 95, 97, 98, 99, 100, 101, 102, 105, 106, 109, 111, 112, 113, 114, 116, 121]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=122) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 95, 97, 98, 99, 100, 101, 102, 105, 106, 109, 111, 112, 113, 114, 116, 121]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 123 schedule 2165 (start 15) gridOrder052 := runOrder052

theorem grid : Lift.gate 123 13 15 frame split 22563
    (Carrier.stop 123 schedule gridOrder052) = true := by decide +kernel

theorem entered : Lift.Entry rule 22563 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-12,29,27⟩ 122 15 22563
    (Carrier.stop 123 schedule gridOrder052) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22563 ≤ 122 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22563 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 121 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 94, 95, 97, 98, 99, 100, 101, 102, 105, 106, 109, 111, 112, 113, 114, 116, 121]

theorem transferred : RawEntry witness split 22563 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22563 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22563 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22563) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22563+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22563) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 122 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22563 frame ∧
      Highway (fun i => orbit v (22563+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=122) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order052
