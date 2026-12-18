import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder181 132 0xa00000100200300000100200300400500600700800000100200300400000000100200000000100200000000100200300400500600700800900000100000100000100000000100200000100000100200000100000100000100200300400500600000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 2069
#last_grid gridOrder181 runOrder181

namespace Order181
def rule := Lift.literal 131 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 74, 76, 78, 81, 83, 86, 87, 89, 91, 93, 103, 104, 107, 108, 111, 112, 117, 126, 130]
def split : Second.Split 9 := ⟨4,5,8,2,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xa00000100200300000100200300400500600700800000100200300400000000100200000000100200000000100200300400500600700800900000100000100000100000000100200000100000100200000100000100000100200300400500600000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 132 schedule :=
  Lift.checked (k:=131) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 74, 76, 78, 81, 83, 86, 87, 89, 91, 93, 103, 104, 107, 108, 111, 112, 117, 126, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=131) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 74, 76, 78, 81, 83, 86, 87, 89, 91, 93, 103, 104, 107, 108, 111, 112, 117, 126, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 132 schedule 2069 (start 11) gridOrder181 := runOrder181

theorem grid : Lift.gate 132 13 11 frame split 18423
    (Carrier.stop 132 schedule gridOrder181) = true := by decide +kernel

theorem entered : Lift.Entry rule 18423 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,25,28⟩ 131 11 18423
    (Carrier.stop 132 schedule gridOrder181) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18423 ≤ 131 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18423 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 130 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 74, 76, 78, 81, 83, 86, 87, 89, 91, 93, 103, 104, 107, 108, 111, 112, 117, 126, 130]

theorem transferred : RawEntry witness split 18423 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18423 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18423 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18423) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18423+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18423) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 131 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18423 frame ∧
      Highway (fun i => orbit v (18423+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=131) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order181
