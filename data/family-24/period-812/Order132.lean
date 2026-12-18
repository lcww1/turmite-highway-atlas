import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder132 106 0xa00b00c00d00e00000100200300400000000100200000100200300000100000100000100200300400500600700000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2219
#last_grid gridOrder132 runOrder132

namespace Order132
def rule := Lift.literal 105 [9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 94, 95, 100]
def split : Second.Split 9 := ⟨1,5,2,5,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00b00c00d00e00000100200300400000000100200000100200300000100000100000100200300400500600700000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 106 schedule :=
  Lift.checked (k:=105) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 94, 95, 100]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=105) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 94, 95, 100]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 106 schedule 2219 (start 13) gridOrder132 := runOrder132

theorem grid : Lift.gate 106 17 13 frame split 24823
    (Carrier.stop 106 schedule gridOrder132) = true := by decide +kernel

theorem entered : Lift.Entry rule 24823 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-16,36,33⟩ 105 13 24823
    (Carrier.stop 106 schedule gridOrder132) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24823 ≤ 105 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24823 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 100 [9, 20, 31, 42, 53, 64, 65, 66, 68, 74, 75, 83, 85, 87, 91, 94, 95, 100]

theorem transferred : RawEntry witness split 24823 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24823 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24823 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24823) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24823+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24823) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 105 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24823 frame ∧
      Highway (fun i => orbit v (24823+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=105) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order132
