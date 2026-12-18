import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder155 105 0xa00000100000100000100200300400500000000000100200000100200300000100200300400000000100000000100200300400500600000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 2162
#last_grid gridOrder155 runOrder155

namespace Order155
def rule := Lift.literal 104 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 99, 101, 103]
def split : Second.Split 9 := ⟨1,7,5,5,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00000100000100000100200300400500000000000100200000100200300000100200300400000000100000000100200300400500600000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 105 schedule :=
  Lift.checked (k:=104) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 99, 101, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=104) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 99, 101, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 105 schedule 2162 (start 14) gridOrder155 := runOrder155

theorem grid : Lift.gate 105 13 14 frame split 19521
    (Carrier.stop 105 schedule gridOrder155) = true := by decide +kernel

theorem entered : Lift.Entry rule 19521 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-15,25,33⟩ 104 14 19521
    (Carrier.stop 105 schedule gridOrder155) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19521 ≤ 104 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19521 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 103 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 75, 76, 78, 79, 84, 88, 91, 92, 93, 99, 101, 103]

theorem transferred : RawEntry witness split 19521 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19521 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19521 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19521) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19521+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19521) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 104 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19521 frame ∧
      Highway (fun i => orbit v (19521+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=104) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order155
