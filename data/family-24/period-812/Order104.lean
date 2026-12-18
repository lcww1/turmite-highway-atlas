import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder104 127 0xa00000000100000000000100000100000000100000100200300000100000100000100000000000100200300400000100200000100000000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 2532
#last_grid gridOrder104 runOrder104

namespace Order104
def rule := Lift.literal 126 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 96, 101, 102, 103, 105, 107, 109, 113, 115, 116, 118, 120, 121, 122, 124, 125]
def split : Second.Split 9 := ⟨5,5,5,1,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xa00000000100000000000100000100000000100000100200300000100000100000100000000000100200300400000100200000100000000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 127 schedule :=
  Lift.checked (k:=126) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 96, 101, 102, 103, 105, 107, 109, 113, 115, 116, 118, 120, 121, 122, 124, 125]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=126) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 96, 101, 102, 103, 105, 107, 109, 113, 115, 116, 118, 120, 121, 122, 124, 125]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 127 schedule 2532 (start 14) gridOrder104 := runOrder104

theorem grid : Lift.gate 127 13 14 frame split 20381
    (Carrier.stop 127 schedule gridOrder104) = true := by decide +kernel

theorem entered : Lift.Entry rule 20381 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-19,24,30⟩ 126 14 20381
    (Carrier.stop 127 schedule gridOrder104) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20381 ≤ 126 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20381 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 125 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 96, 101, 102, 103, 105, 107, 109, 113, 115, 116, 118, 120, 121, 122, 124, 125]

theorem transferred : RawEntry witness split 20381 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20381 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20381 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20381) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20381+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20381) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 126 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20381 frame ∧
      Highway (fun i => orbit v (20381+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=126) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order104
