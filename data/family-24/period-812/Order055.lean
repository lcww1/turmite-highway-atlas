import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder055 122 0xa00b00c00d00e00f01001101201301401500000000100000100000000100200000100200000100200300000100000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 2442
#last_grid gridOrder055 runOrder055

namespace Order055
def rule := Lift.literal 121 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 97, 100, 103, 104, 106, 108, 109]
def split : Second.Split 9 := ⟨0,5,5,6,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xa00b00c00d00e00f01001101201301401500000000100000100000000100200000100200000100200300000100000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 122 schedule :=
  Lift.checked (k:=121) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 97, 100, 103, 104, 106, 108, 109]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=121) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 97, 100, 103, 104, 106, 108, 109]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 122 schedule 2442 (start 12) gridOrder055 := runOrder055

theorem grid : Lift.gate 122 13 12 frame split 22053
    (Carrier.stop 122 schedule gridOrder055) = true := by decide +kernel

theorem entered : Lift.Entry rule 22053 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-17,23,36⟩ 121 12 22053
    (Carrier.stop 122 schedule gridOrder055) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22053 ≤ 121 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22053 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 111 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 97, 100, 103, 104, 106, 108, 109]

theorem transferred : RawEntry witness split 22053 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22053 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22053 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22053) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22053+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=22053) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 121 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22053 frame ∧
      Highway (fun i => orbit v (22053+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=121) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order055
