import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder110 114 0xa00b00c00d00e00000000000100000100200000000000000100200300400000100200000100200300400500000100000000000000000100000000000000100200300400500000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1607
#last_grid gridOrder110 runOrder110

namespace Order110
def rule := Lift.literal 113 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 90, 93, 98, 99, 100, 101, 104, 106, 107, 108]
def split : Second.Split 9 := ⟨5,4,9,1,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00d00e00000000000100000100200000000000000100200300400000100200000100200300400500000100000000000000000100000000000000100200300400500000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 114 schedule :=
  Lift.checked (k:=113) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 90, 93, 98, 99, 100, 101, 104, 106, 107, 108]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=113) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 90, 93, 98, 99, 100, 101, 104, 106, 107, 108]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 114 schedule 1607 (start 11) gridOrder110 := runOrder110

theorem grid : Lift.gate 114 13 11 frame split 14055
    (Carrier.stop 114 schedule gridOrder110) = true := by decide +kernel

theorem entered : Lift.Entry rule 14055 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,26⟩ 113 11 14055
    (Carrier.stop 114 schedule gridOrder110) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14055 ≤ 113 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14055 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 108 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 90, 93, 98, 99, 100, 101, 104, 106, 107, 108]

theorem transferred : RawEntry witness split 14055 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14055 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14055 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14055) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14055+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=14055) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 113 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14055 frame ∧
      Highway (fun i => orbit v (14055+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=113) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order110
