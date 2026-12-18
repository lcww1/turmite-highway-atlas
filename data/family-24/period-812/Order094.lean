import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder094 136 0xa00b00c00d00e00f00000000100200000100200300000000000000100200000100000100000000100200300000000000000000000000100200000100200300400000000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 2936
#last_grid gridOrder094 runOrder094

namespace Order094
def rule := Lift.literal 135 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 113, 115, 118, 119, 120, 121, 125, 128, 129]
def split : Second.Split 9 := ⟨5,6,5,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00c00d00e00f00000000100200000100200300000000000000100200000100000100000000100200300000000000000000000000100200000100200300400000000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 136 schedule :=
  Lift.checked (k:=135) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 113, 115, 118, 119, 120, 121, 125, 128, 129]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=135) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 113, 115, 118, 119, 120, 121, 125, 128, 129]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 136 schedule 2936 (start 12) gridOrder094 := runOrder094

theorem grid : Lift.gate 136 13 12 frame split 23565
    (Carrier.stop 136 schedule gridOrder094) = true := by decide +kernel

theorem entered : Lift.Entry rule 23565 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,23,34⟩ 135 12 23565
    (Carrier.stop 136 schedule gridOrder094) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23565 ≤ 135 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23565 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 129 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 113, 115, 118, 119, 120, 121, 125, 128, 129]

theorem transferred : RawEntry witness split 23565 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23565 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23565 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23565) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23565+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23565) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 135 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23565 frame ∧
      Highway (fun i => orbit v (23565+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=135) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order094
