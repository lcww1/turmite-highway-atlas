import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder071 124 0xa00b00c00000000000100200300000100000100200000000100000000000100000100200300400500600700800000000100000000100200300000000100000000000000000000000100000000100200300000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1693
#last_grid gridOrder071 runOrder071

namespace Order071
def rule := Lift.literal 123 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 89, 90, 92, 93, 102, 104, 105, 106, 108, 109, 112, 114, 118, 119, 120]
def split : Second.Split 9 := ⟨6,0,8,0,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xa00b00c00000000000100200300000100000100200000000100000000000100000100200300400500600700800000000100000000100200300000000100000000000000000000000100000000100200300000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 89, 90, 92, 93, 102, 104, 105, 106, 108, 109, 112, 114, 118, 119, 120]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=123) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 89, 90, 92, 93, 102, 104, 105, 106, 108, 109, 112, 114, 118, 119, 120]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 1693 (start 11) gridOrder071 := runOrder071

theorem grid : Lift.gate 124 19 11 frame split 16956
    (Carrier.stop 124 schedule gridOrder071) = true := by decide +kernel

theorem entered : Lift.Entry rule 16956 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,27,29⟩ 123 11 16956
    (Carrier.stop 124 schedule gridOrder071) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16956 ≤ 123 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16956 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 120 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 89, 90, 92, 93, 102, 104, 105, 106, 108, 109, 112, 114, 118, 119, 120]

theorem transferred : RawEntry witness split 16956 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16956 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16956 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16956) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16956+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=16956) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 123 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16956 frame ∧
      Highway (fun i => orbit v (16956+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=123) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order071
