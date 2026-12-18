import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder210 111 0xa00b00c00000000000100200000000000100000100200000100200000100000000000100200300400500600000000000100200000100200300400000000100200300000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1455
#last_grid gridOrder210 runOrder210

namespace Order210
def rule := Lift.literal 110 [9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 95, 98, 100, 101, 102, 105, 106, 107]
def split : Second.Split 9 := ⟨4,2,9,2,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00000000000100200000000000100000100200000100200000100000000000100200300400500600000000000100200000100200300400000000100200300000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 111 schedule :=
  Lift.checked (k:=110) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 95, 98, 100, 101, 102, 105, 106, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=110) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 95, 98, 100, 101, 102, 105, 106, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 111 schedule 1455 (start 11) gridOrder210 := runOrder210

theorem grid : Lift.gate 111 13 11 frame split 14547
    (Carrier.stop 111 schedule gridOrder210) = true := by decide +kernel

theorem entered : Lift.Entry rule 14547 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,26⟩ 110 11 14547
    (Carrier.stop 111 schedule gridOrder210) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14547 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14547 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 107 [9, 20, 31, 42, 53, 63, 64, 66, 70, 71, 76, 79, 80, 81, 88, 89, 90, 92, 95, 98, 100, 101, 102, 105, 106, 107]

theorem transferred : RawEntry witness split 14547 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14547 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14547 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14547) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14547+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14547) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14547 frame ∧
      Highway (fun i => orbit v (14547+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order210
