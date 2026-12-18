import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder117 147 0xa00000100000000000000100200300000000100000100200300000000100000100000000100200000100000000100200000000100000100200300400500600000100200300000000100200300000100200000100000100200000100200300400000100200000100000100000100000100000000000100200000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 4689
#last_grid gridOrder117 runOrder117

namespace Order117
def rule := Lift.literal 146 [9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 71, 73, 75, 77, 79, 82, 87, 90, 92, 95, 99, 100, 104, 111, 113, 114, 117, 118, 120, 123, 124, 126, 128, 129, 133, 135, 136, 140, 141, 142, 143, 145]
def split : Second.Split 9 := ⟨5,4,2,1,3,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0xa00000100000000000000100200300000000100000100200300000000100000100000000100200000100000000100200000000100000100200300400500600000100200300000000100200300000100200000100000100200000100200300400000100200000100000100000100000100000000000100200000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 71, 73, 75, 77, 79, 82, 87, 90, 92, 95, 99, 100, 104, 111, 113, 114, 117, 118, 120, 123, 124, 126, 128, 129, 133, 135, 136, 140, 141, 142, 143, 145]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=146) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 71, 73, 75, 77, 79, 82, 87, 90, 92, 95, 99, 100, 104, 111, 113, 114, 117, 118, 120, 123, 124, 126, 128, 129, 133, 135, 136, 140, 141, 142, 143, 145]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 4689 (start 19) gridOrder117 := runOrder117

theorem grid : Lift.gate 147 21 19 frame split 35971
    (Carrier.stop 147 schedule gridOrder117) = true := by decide +kernel

theorem entered : Lift.Entry rule 35971 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-22,42,34⟩ 146 19 35971
    (Carrier.stop 147 schedule gridOrder117) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35971 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35971 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 145 [9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 71, 73, 75, 77, 79, 82, 87, 90, 92, 95, 99, 100, 104, 111, 113, 114, 117, 118, 120, 123, 124, 126, 128, 129, 133, 135, 136, 140, 141, 142, 143, 145]

theorem transferred : RawEntry witness split 35971 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35971 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35971 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=35971) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35971+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=35971) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35971 frame ∧
      Highway (fun i => orbit v (35971+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order117
