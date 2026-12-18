import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder002 119 0xa00000000100000100200000000100200000000000000000100000000100000000000100200300000000100200300400500600000000000100200300000000100000100200000100200000000100200000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 20 "" 16384 2935
#last_grid gridOrder002 runOrder002

namespace Order002
def rule := Lift.literal 118 [9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 110, 111, 114, 116, 117]
def split : Second.Split 9 := ⟨0,0,2,6,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00000000100000100200000000100200000000000000000100000000100000000000100200300000000100200300400500600000000000100200300000000100000100200000100200000000100200000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 119 schedule :=
  Lift.checked (k:=118) (rs:=[9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 110, 111, 114, 116, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=118) (rs:=[9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 110, 111, 114, 116, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 119 schedule 2935 (start 20) gridOrder002 := runOrder002

theorem grid : Lift.gate 119 13 20 frame split 27651
    (Carrier.stop 119 schedule gridOrder002) = true := by decide +kernel

theorem entered : Lift.Entry rule 27651 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-12,38,29⟩ 118 20 27651
    (Carrier.stop 119 schedule gridOrder002) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27651 ≤ 118 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27651 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 117 [9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 96, 97, 98, 100, 101, 103, 104, 105, 106, 107, 110, 111, 114, 116, 117]

theorem transferred : RawEntry witness split 27651 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27651 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27651 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27651) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27651+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=27651) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 118 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27651 frame ∧
      Highway (fun i => orbit v (27651+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=118) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order002
