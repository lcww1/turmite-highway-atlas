import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder112 105 0xa00b00c00d00000100000100000000100000100000100200300000100000100000100200300400500600700000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2219
#last_grid gridOrder112 runOrder112

namespace Order112
def rule := Lift.literal 104 [9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 93, 95, 96, 98, 100]
def split : Second.Split 9 := ⟨1,3,2,5,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00b00c00d00000100000100000000100000100000100200300000100000100000100200300400500600700000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 105 schedule :=
  Lift.checked (k:=104) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 93, 95, 96, 98, 100]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=104) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 93, 95, 96, 98, 100]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 105 schedule 2219 (start 13) gridOrder112 := runOrder112

theorem grid : Lift.gate 105 17 13 frame split 24775
    (Carrier.stop 105 schedule gridOrder112) = true := by decide +kernel

theorem entered : Lift.Entry rule 24775 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-16,36,33⟩ 104 13 24775
    (Carrier.stop 105 schedule gridOrder112) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24775 ≤ 104 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24775 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 100 [9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 93, 95, 96, 98, 100]

theorem transferred : RawEntry witness split 24775 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24775 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24775 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24775) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24775+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24775) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 104 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24775 frame ∧
      Highway (fun i => orbit v (24775+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=104) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order112
