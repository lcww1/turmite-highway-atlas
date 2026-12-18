import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder127 148 0xa00000100000000100000100200300400000000100200300400000000000000100000100000000100000100200000100200000000100200300400500600700800900000100200300400500600700800900a00000000100000000000000000100000000100200300000100200000100200300400500000000000000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 16 "" 16384 4596
#last_grid gridOrder127 runOrder127

namespace Order127
def rule := Lift.literal 147 [9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 69, 75, 78, 82, 83, 85, 86, 87, 88, 89, 91, 92, 103, 113, 114, 117, 120, 122, 123, 125, 127, 128, 129, 130, 135, 136, 141, 143, 144, 146]
def split : Second.Split 9 := ⟨1,4,7,5,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xa00000100000000100000100200300400000000100200300400000000000000100000100000000100000100200000100200000000100200300400500600700800900000100200300400500600700800900a00000000100000000000000000100000000100200300000100200000100200300400500000000000000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 69, 75, 78, 82, 83, 85, 86, 87, 88, 89, 91, 92, 103, 113, 114, 117, 120, 122, 123, 125, 127, 128, 129, 130, 135, 136, 141, 143, 144, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=147) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 69, 75, 78, 82, 83, 85, 86, 87, 88, 89, 91, 92, 103, 113, 114, 117, 120, 122, 123, 125, 127, 128, 129, 130, 135, 136, 141, 143, 144, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 4596 (start 16) gridOrder127 := runOrder127

theorem grid : Lift.gate 148 13 16 frame split 37937
    (Carrier.stop 148 schedule gridOrder127) = true := by decide +kernel

theorem entered : Lift.Entry rule 37937 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-13,33,38⟩ 147 16 37937
    (Carrier.stop 148 schedule gridOrder127) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37937 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37937 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 69, 75, 78, 82, 83, 85, 86, 87, 88, 89, 91, 92, 103, 113, 114, 117, 120, 122, 123, 125, 127, 128, 129, 130, 135, 136, 141, 143, 144, 146]

theorem transferred : RawEntry witness split 37937 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37937 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37937 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37937) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37937+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37937) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37937 frame ∧
      Highway (fun i => orbit v (37937+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order127
