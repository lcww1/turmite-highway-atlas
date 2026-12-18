import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder063 148 0xa00b00c00d00e00f01001101201301400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 3009
#last_grid gridOrder063 runOrder063

namespace Order063
def rule := Lift.literal 147 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136]
def split : Second.Split 9 := ⟨0,6,3,6,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,20),.north⟩
def schedule := 0xa00b00c00d00e00f01001101201301400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=147) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 3009 (start 23) gridOrder063 := runOrder063

theorem grid : Lift.gate 148 13 23 frame split 25609
    (Carrier.stop 148 schedule gridOrder063) = true := by decide +kernel

theorem entered : Lift.Entry rule 25609 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-12,30,34⟩ 147 23 25609
    (Carrier.stop 148 schedule gridOrder063) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25609 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25609 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93]

theorem transferred : RawEntry witness split 25609 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25609 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25609 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25609) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25609+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=25609) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25609 frame ∧
      Highway (fun i => orbit v (25609+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order063
