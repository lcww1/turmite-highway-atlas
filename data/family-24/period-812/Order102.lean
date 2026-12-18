import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder102 114 0xa00b00000000100200000000100000100000000100000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 1916
#last_grid gridOrder102 runOrder102

namespace Order102
def rule := Lift.literal 113 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 110, 111]
def split : Second.Split 9 := ⟨5,5,7,1,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xa00b00000000100200000000100000100000000100000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 114 schedule :=
  Lift.checked (k:=113) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 110, 111]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=113) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 110, 111]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 114 schedule 1916 (start 14) gridOrder102 := runOrder102

theorem grid : Lift.gate 114 13 14 frame split 20321
    (Carrier.stop 114 schedule gridOrder102) = true := by decide +kernel

theorem entered : Lift.Entry rule 20321 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,30,25⟩ 113 14 20321
    (Carrier.stop 114 schedule gridOrder102) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20321 ≤ 113 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20321 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 111 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 101, 102, 104, 106, 107, 110, 111]

theorem transferred : RawEntry witness split 20321 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20321 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20321 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20321) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20321+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20321) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 113 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20321 frame ∧
      Highway (fun i => orbit v (20321+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=113) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order102
