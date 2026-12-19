import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder054 131 0xb00c00d00000100000000000000100000100200300400000000000000100200300400000000100200300000000000000100200000000100200300000000100200300400000100200000100200300400000000100200300000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1901
#last_grid gridOrder054 runOrder054

namespace Order054
def rule := Lift.literal 130 [10, 22, 34, 46, 58, 69, 70, 72, 76, 77, 82, 85, 90, 91, 95, 96, 99, 100, 101, 102, 106, 107, 112, 113, 114, 115, 120, 122, 123, 124, 125, 127]
def split : Second.Split 10 := ⟨0,4,10,7,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00c00d00000100000000000000100000100200300400000000000000100200300400000000100200300000000000000100200000000100200300000000100200300400000100200000100200300400000000100200300000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 131 schedule :=
  Lift.checked (k:=130) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 76, 77, 82, 85, 90, 91, 95, 96, 99, 100, 101, 102, 106, 107, 112, 113, 114, 115, 120, 122, 123, 124, 125, 127]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=130) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 76, 77, 82, 85, 90, 91, 95, 96, 99, 100, 101, 102, 106, 107, 112, 113, 114, 115, 120, 122, 123, 124, 125, 127]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 131 schedule 1901 (start 11) gridOrder054 := runOrder054

theorem grid : Lift.gate 131 13 11 frame split 19179
    (Carrier.stop 131 schedule gridOrder054) = true := by decide +kernel

theorem entered : Lift.Entry rule 19179 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,26,28⟩ 130 11 19179
    (Carrier.stop 131 schedule gridOrder054) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19179 ≤ 130 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19179 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 127 [10, 22, 34, 46, 58, 69, 70, 72, 76, 77, 82, 85, 90, 91, 95, 96, 99, 100, 101, 102, 106, 107, 112, 113, 114, 115, 120, 122, 123, 124, 125, 127]

theorem transferred : RawEntry witness split 19179 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19179 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19179 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=19179) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19179+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=19179) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 130 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19179 frame ∧
      Highway (fun i => orbit v (19179+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=130) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order054
