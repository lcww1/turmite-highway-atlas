import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder091 132 0xa00000000100000000100000100200300000100000100200300400000000000100000100200300400500000100000000000100200000100200300400500000000000100200000100000100000000000100000100000100200300000000100200000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 3070
#last_grid gridOrder091 runOrder091

namespace Order091
def rule := Lift.literal 131 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 88, 89, 90, 96, 99, 100, 101, 103, 109, 111, 112, 113, 118, 120, 124, 126, 127, 129, 130]
def split : Second.Split 9 := ⟨1,1,1,5,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xa00000000100000000100000100200300000100000100200300400000000000100000100200300400500000100000000000100200000100200300400500000000000100200000100000100000000000100000100000100200300000000100200000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 132 schedule :=
  Lift.checked (k:=131) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 88, 89, 90, 96, 99, 100, 101, 103, 109, 111, 112, 113, 118, 120, 124, 126, 127, 129, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=131) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 88, 89, 90, 96, 99, 100, 101, 103, 109, 111, 112, 113, 118, 120, 124, 126, 127, 129, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 132 schedule 3070 (start 13) gridOrder091 := runOrder091

theorem grid : Lift.gate 132 13 13 frame split 24509
    (Carrier.stop 132 schedule gridOrder091) = true := by decide +kernel

theorem entered : Lift.Entry rule 24509 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-21,27,33⟩ 131 13 24509
    (Carrier.stop 132 schedule gridOrder091) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24509 ≤ 131 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24509 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 130 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 70, 71, 75, 77, 79, 80, 81, 83, 85, 88, 89, 90, 96, 99, 100, 101, 103, 109, 111, 112, 113, 118, 120, 124, 126, 127, 129, 130]

theorem transferred : RawEntry witness split 24509 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24509 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24509 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24509) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24509+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24509) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 131 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24509 frame ∧
      Highway (fun i => orbit v (24509+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=131) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order091
