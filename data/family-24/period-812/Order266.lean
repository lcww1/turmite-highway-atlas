import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder266 145 0xa00b00c00d00e00f01001100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000000100200000000100000000100200000100200300000100000000100000100200300000100000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 4196
#last_grid gridOrder266 runOrder266

namespace Order266
def rule := Lift.literal 144 [9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 72, 74, 75, 77, 81, 84, 85, 87, 88, 91, 92, 93, 103, 114, 125, 136]
def split : Second.Split 9 := ⟨3,5,3,3,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-26),.south⟩
def schedule := 0xa00b00c00d00e00f01001100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000000100200000000100000000100200000100200300000100000000100000100200300000100000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 145 schedule :=
  Lift.checked (k:=144) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 72, 74, 75, 77, 81, 84, 85, 87, 88, 91, 92, 93, 103, 114, 125, 136]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=144) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 72, 74, 75, 77, 81, 84, 85, 87, 88, 91, 92, 93, 103, 114, 125, 136]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 145 schedule 4196 (start 12) gridOrder266 := runOrder266

theorem grid : Lift.gate 145 15 12 frame split 34841
    (Carrier.stop 145 schedule gridOrder266) = true := by decide +kernel

theorem entered : Lift.Entry rule 34841 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-29,34,37⟩ 144 12 34841
    (Carrier.stop 145 schedule gridOrder266) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34841 ≤ 144 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34841 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 72, 74, 75, 77, 81, 84, 85, 87, 88, 91, 92, 93]

theorem transferred : RawEntry witness split 34841 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34841 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34841 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=34841) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34841+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=34841) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 144 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34841 frame ∧
      Highway (fun i => orbit v (34841+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=144) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order266
