import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder048 108 0xa00b00c00d00000100200300400500600700800900a00b00000100000000000100000000100200000000000000100000000000100000100000100000000000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2006
#last_grid gridOrder048 runOrder048

namespace Order048
def rule := Lift.literal 107 [9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 70, 72, 74, 75, 76, 78, 79, 80, 81, 84, 85, 87, 88, 89, 91, 103]
def split : Second.Split 9 := ⟨6,3,1,0,4,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,10),.west⟩
def schedule := 0xa00b00c00d00000100200300400500600700800900a00b00000100000000000100000000100200000000000000100000000000100000100000100000000000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 108 schedule :=
  Lift.checked (k:=107) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 70, 72, 74, 75, 76, 78, 79, 80, 81, 84, 85, 87, 88, 89, 91, 103]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=107) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 70, 72, 74, 75, 76, 78, 79, 80, 81, 84, 85, 87, 88, 89, 91, 103]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 108 schedule 2006 (start 13) gridOrder048 := runOrder048

theorem grid : Lift.gate 108 15 13 frame split 18856
    (Carrier.stop 108 schedule gridOrder048) = true := by decide +kernel

theorem entered : Lift.Entry rule 18856 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-16,25,30⟩ 107 13 18856
    (Carrier.stop 108 schedule gridOrder048) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18856 ≤ 107 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18856 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 70, 72, 74, 75, 76, 78, 79, 80, 81, 84, 85, 87, 88, 89, 91]

theorem transferred : RawEntry witness split 18856 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18856 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18856 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18856) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18856+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18856) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 107 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18856 frame ∧
      Highway (fun i => orbit v (18856+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=107) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order048
