import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder252 160 0xa00b00c00d00e00f00000000100000100000100200300400500600000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000100000000000000000100200000000100000100200000100200300400000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 3227
#last_grid gridOrder252 runOrder252

namespace Order252
def rule := Lift.literal 159 [9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 141, 148, 150, 152, 153]
def split : Second.Split 9 := ⟨3,1,2,3,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00b00c00d00e00f00000000100000100000100200300400500600000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000100000000000000000100200000000100000100200000100200300400000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 141, 148, 150, 152, 153]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=159) (rs:=[9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 141, 148, 150, 152, 153]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 3227 (start 15) gridOrder252 := runOrder252

theorem grid : Lift.gate 160 13 15 frame split 26235
    (Carrier.stop 160 schedule gridOrder252) = true := by decide +kernel

theorem entered : Lift.Entry rule 26235 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-12,27,28⟩ 159 15 26235
    (Carrier.stop 160 schedule gridOrder252) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26235 ≤ 159 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26235 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 153 [9, 20, 31, 42, 53, 63, 68, 73, 76, 78, 79, 82, 83, 84, 85, 86, 88, 89, 91, 92, 103, 114, 125, 136, 141, 148, 150, 152, 153]

theorem transferred : RawEntry witness split 26235 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26235 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26235 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26235) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26235+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26235) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 159 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26235 frame ∧
      Highway (fun i => orbit v (26235+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=159) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order252
