import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder079 107 0xa00b00c00000100200300400500600700800900a00000000000100000100000000000000000100200000100200300400000100000100200000100200000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 1522
#last_grid gridOrder079 runOrder079

namespace Order079
def rule := Lift.literal 106 [9, 20, 31, 42, 53, 63, 64, 65, 66, 69, 72, 74, 79, 82, 83, 84, 85, 86, 88, 90, 91, 92, 103]
def split : Second.Split 9 := ⟨6,0,0,0,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-14),.south⟩
def schedule := 0xa00b00c00000100200300400500600700800900a00000000000100000100000000000000000100200000100200300400000100000100200000100200000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 107 schedule :=
  Lift.checked (k:=106) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 69, 72, 74, 79, 82, 83, 84, 85, 86, 88, 90, 91, 92, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=106) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 69, 72, 74, 79, 82, 83, 84, 85, 86, 88, 90, 91, 92, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 107 schedule 1522 (start 14) gridOrder079 := runOrder079

theorem grid : Lift.gate 107 13 14 frame split 14113
    (Carrier.stop 107 schedule gridOrder079) = true := by decide +kernel

theorem entered : Lift.Entry rule 14113 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-15,24,21⟩ 106 14 14113
    (Carrier.stop 107 schedule gridOrder079) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14113 ≤ 106 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14113 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 65, 66, 69, 72, 74, 79, 82, 83, 84, 85, 86, 88, 90, 91, 92]

theorem transferred : RawEntry witness split 14113 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14113 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14113 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14113) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14113+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14113) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 106 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14113 frame ∧
      Highway (fun i => orbit v (14113+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=106) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order079
