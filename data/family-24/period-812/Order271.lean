import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder271 138 0xa00b00c00000000000100200300000000100000000100200300400000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100000000000000000100200300000000000100200300000000100200000100200300000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 18 "" 16384 4895
#last_grid gridOrder271 runOrder271

namespace Order271
def rule := Lift.literal 137 [9, 20, 31, 42, 53, 63, 68, 72, 75, 76, 80, 81, 82, 86, 87, 88, 89, 90, 92, 103, 114, 119, 124, 125, 127, 128, 132, 133, 134]
def split : Second.Split 9 := ⟨3,3,1,3,4,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(28,2),.east⟩
def schedule := 0xa00b00c00000000000100200300000000100000000100200300400000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100000000000000000100200300000000000100200300000000100200000100200300000100200300400000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 138 schedule :=
  Lift.checked (k:=137) (rs:=[9, 20, 31, 42, 53, 63, 68, 72, 75, 76, 80, 81, 82, 86, 87, 88, 89, 90, 92, 103, 114, 119, 124, 125, 127, 128, 132, 133, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=137) (rs:=[9, 20, 31, 42, 53, 63, 68, 72, 75, 76, 80, 81, 82, 86, 87, 88, 89, 90, 92, 103, 114, 119, 124, 125, 127, 128, 132, 133, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 138 schedule 4895 (start 18) gridOrder271 := runOrder271

theorem grid : Lift.gate 138 26 18 frame split 43724
    (Carrier.stop 138 schedule gridOrder271) = true := by decide +kernel

theorem entered : Lift.Entry rule 43724 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-12,44,35⟩ 137 18 43724
    (Carrier.stop 138 schedule gridOrder271) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43724 ≤ 137 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43724 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 134 [9, 20, 31, 42, 53, 63, 68, 72, 75, 76, 80, 81, 82, 86, 87, 88, 89, 90, 92, 103, 114, 119, 124, 125, 127, 128, 132, 133, 134]

theorem transferred : RawEntry witness split 43724 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43724 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43724 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=43724) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43724+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=43724) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 137 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43724 frame ∧
      Highway (fun i => orbit v (43724+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=137) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order271
