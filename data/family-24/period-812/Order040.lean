import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder040 109 0xa00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100000100200000100000000100000100200000100200300000100200300000000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 2920
#last_grid gridOrder040 runOrder040

namespace Order040
def rule := Lift.literal 108 [9, 20, 31, 42, 53, 63, 64, 66, 67, 71, 75, 78, 80, 81, 83, 86, 88, 103]
def split : Second.Split 9 := ⟨6,3,9,0,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-1),.north⟩
def schedule := 0xa00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100000100200000100000000100000100200000100200300000100200300000000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 109 schedule :=
  Lift.checked (k:=108) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 67, 71, 75, 78, 80, 81, 83, 86, 88, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=108) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 67, 71, 75, 78, 80, 81, 83, 86, 88, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 109 schedule 2920 (start 15) gridOrder040 := runOrder040

theorem grid : Lift.gate 109 27 15 frame split 26123
    (Carrier.stop 109 schedule gridOrder040) = true := by decide +kernel

theorem entered : Lift.Entry rule 26123 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-23,36,38⟩ 108 15 26123
    (Carrier.stop 109 schedule gridOrder040) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26123 ≤ 108 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26123 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 66, 67, 71, 75, 78, 80, 81, 83, 86, 88]

theorem transferred : RawEntry witness split 26123 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26123 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26123 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26123) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26123+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26123) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 108 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26123 frame ∧
      Highway (fun i => orbit v (26123+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=108) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order040
