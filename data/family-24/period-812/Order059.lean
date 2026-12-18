import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder059 103 0xa00b00c00d00e00f01001101200000000100200000100000000000100000000000100000000000000100000000000100200000100000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1692
#last_grid gridOrder059 runOrder059

namespace Order059
def rule := Lift.literal 102 [9, 20, 31, 42, 53, 63, 64, 65, 67, 69, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 89, 92, 93]
def split : Second.Split 9 := ⟨6,2,0,0,5,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0xa00b00c00d00e00f01001101200000000100200000100000000000100000000000100000000000000100000000000100200000100000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 103 schedule :=
  Lift.checked (k:=102) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 69, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 89, 92, 93]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=102) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 69, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 89, 92, 93]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 103 schedule 1692 (start 11) gridOrder059 := runOrder059

theorem grid : Lift.gate 103 13 11 frame split 15341
    (Carrier.stop 103 schedule gridOrder059) = true := by decide +kernel

theorem entered : Lift.Entry rule 15341 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-17,25,27⟩ 102 11 15341
    (Carrier.stop 103 schedule gridOrder059) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 15341 ≤ 102 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 15341 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 65, 67, 69, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 85, 86, 87, 89, 92, 93]

theorem transferred : RawEntry witness split 15341 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 15341 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 15341 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15341) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (15341+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=15341) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 102 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 15341 frame ∧
      Highway (fun i => orbit v (15341+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=102) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order059
