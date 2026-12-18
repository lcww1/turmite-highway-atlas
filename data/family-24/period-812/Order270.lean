import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder270 111 0xa00b00c00000100000000100000100200300400500000000100000100000000100200000000100200300400500600000100000000000100200300400000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1335
#last_grid gridOrder270 runOrder270

namespace Order270
def rule := Lift.literal 110 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 75, 76, 77, 79, 86, 87, 90, 91, 93, 95, 96, 102, 104, 105, 107]
def split : Second.Split 9 := ⟨3,4,9,3,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00000100000000100000100200300400500000000100000100000000100200000000100200300400500600000100000000000100200300400000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 111 schedule :=
  Lift.checked (k:=110) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 75, 76, 77, 79, 86, 87, 90, 91, 93, 95, 96, 102, 104, 105, 107]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=110) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 75, 76, 77, 79, 86, 87, 90, 91, 93, 95, 96, 102, 104, 105, 107]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 111 schedule 1335 (start 11) gridOrder270 := runOrder270

theorem grid : Lift.gate 111 13 11 frame split 13139
    (Carrier.stop 111 schedule gridOrder270) = true := by decide +kernel

theorem entered : Lift.Entry rule 13139 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,24⟩ 110 11 13139
    (Carrier.stop 111 schedule gridOrder270) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13139 ≤ 110 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13139 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 107 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 75, 76, 77, 79, 86, 87, 90, 91, 93, 95, 96, 102, 104, 105, 107]

theorem transferred : RawEntry witness split 13139 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13139 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13139 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13139) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13139+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13139) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 110 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13139 frame ∧
      Highway (fun i => orbit v (13139+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=110) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order270
