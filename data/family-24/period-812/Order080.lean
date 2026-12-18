import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder080 115 0xa00000000000000100200000100000000000100200300000000000100000100200300400500600700000000000000100200300400000100200000100200300000000100200300000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1543
#last_grid gridOrder080 runOrder080

namespace Order080
def rule := Lift.literal 114 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 95, 97, 98, 99, 103, 104, 105, 107, 110, 111, 112, 113]
def split : Second.Split 9 := ⟨5,7,9,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00000000000000100200000100000000000100200300000000000100000100200300400500600700000000000000100200300400000100200000100200300000000100200300000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 115 schedule :=
  Lift.checked (k:=114) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 95, 97, 98, 99, 103, 104, 105, 107, 110, 111, 112, 113]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=114) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 95, 97, 98, 99, 103, 104, 105, 107, 110, 111, 112, 113]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 115 schedule 1543 (start 11) gridOrder080 := runOrder080

theorem grid : Lift.gate 115 13 11 frame split 14019
    (Carrier.stop 115 schedule gridOrder080) = true := by decide +kernel

theorem entered : Lift.Entry rule 14019 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,26⟩ 114 11 14019
    (Carrier.stop 115 schedule gridOrder080) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14019 ≤ 114 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14019 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 113 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 71, 72, 76, 79, 84, 85, 86, 87, 95, 97, 98, 99, 103, 104, 105, 107, 110, 111, 112, 113]

theorem transferred : RawEntry witness split 14019 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14019 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14019 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14019) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14019+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14019) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 114 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14019 frame ∧
      Highway (fun i => orbit v (14019+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=114) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order080
