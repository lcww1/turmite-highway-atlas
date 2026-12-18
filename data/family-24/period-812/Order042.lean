import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder042 108 0xa00b00c00d00000100200300400500600700800900a00b00000100200300400500600000000000100200300000000100000100200000100200000000100200000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 1893
#last_grid gridOrder042 runOrder042

namespace Order042
def rule := Lift.literal 107 [9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 103]
def split : Second.Split 9 := ⟨0,4,2,6,3,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00b00c00d00000100200300400500600700800900a00b00000100200300400500600000000000100200300000000100000100200000100200000000100200000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 108 schedule :=
  Lift.checked (k:=107) (rs:=[9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=107) (rs:=[9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 108 schedule 1893 (start 15) gridOrder042 := runOrder042

theorem grid : Lift.gate 108 13 15 frame split 18619
    (Carrier.stop 108 schedule gridOrder042) = true := by decide +kernel

theorem entered : Lift.Entry rule 18619 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-12,25,27⟩ 107 15 18619
    (Carrier.stop 108 schedule gridOrder042) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18619 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18619 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91]

theorem transferred : RawEntry witness split 18619 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18619 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18619 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18619) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18619+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18619) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18619 frame ∧
      Highway (fun i => orbit v (18619+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order042
