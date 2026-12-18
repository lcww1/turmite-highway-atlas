import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder260 109 0xa00b00c00d00000100000100200300000100200300400000100000100000100000000000000100200300000000000000000100000000100200300400500600000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1457
#last_grid gridOrder260 runOrder260

namespace Order260
def rule := Lift.literal 108 [9, 20, 31, 42, 53, 63, 64, 66, 73, 74, 76, 77, 78, 79, 80, 84, 85, 86, 87, 89, 91, 93, 98, 102, 104]
def split : Second.Split 9 := ⟨3,5,9,3,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00d00000100000100200300000100200300400000100000100000100000000000000100200300000000000000000100000000100200300400500600000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 109 schedule :=
  Lift.checked (k:=108) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 73, 74, 76, 77, 78, 79, 80, 84, 85, 86, 87, 89, 91, 93, 98, 102, 104]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=108) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 73, 74, 76, 77, 78, 79, 80, 84, 85, 86, 87, 89, 91, 93, 98, 102, 104]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 109 schedule 1457 (start 11) gridOrder260 := runOrder260

theorem grid : Lift.gate 109 13 11 frame split 13667
    (Carrier.stop 109 schedule gridOrder260) = true := by decide +kernel

theorem entered : Lift.Entry rule 13667 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,26⟩ 108 11 13667
    (Carrier.stop 109 schedule gridOrder260) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13667 ≤ 108 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13667 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 104 [9, 20, 31, 42, 53, 63, 64, 66, 73, 74, 76, 77, 78, 79, 80, 84, 85, 86, 87, 89, 91, 93, 98, 102, 104]

theorem transferred : RawEntry witness split 13667 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13667 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13667 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13667) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13667+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13667) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 108 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13667 frame ∧
      Highway (fun i => orbit v (13667+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=108) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order260
