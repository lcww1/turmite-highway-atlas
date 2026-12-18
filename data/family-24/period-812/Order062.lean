import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder062 150 0xa00b00000100200300000000100200000100200300000000100000100000000100200300400000000000000100200000100200300000100200000100200300400500600700000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 3913
#last_grid gridOrder062 runOrder062

namespace Order062
def rule := Lift.literal 149 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 111, 114, 118, 121, 122, 123, 124, 129, 130, 132, 134, 135, 139, 142, 143, 147]
def split : Second.Split 9 := ⟨0,6,2,6,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0xa00b00000100200300000000100200000100200300000000100000100000000100200300400000000000000100200000100200300000100200000100200300400500600700000100200300400500600700800900a00b00000000000100000000100200300000000100000000000000000100200000000100000000000000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 111, 114, 118, 121, 122, 123, 124, 129, 130, 132, 134, 135, 139, 142, 143, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=149) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 111, 114, 118, 121, 122, 123, 124, 129, 130, 132, 134, 135, 139, 142, 143, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 3913 (start 19) gridOrder062 := runOrder062

theorem grid : Lift.gate 150 16 19 frame split 24967
    (Carrier.stop 150 schedule gridOrder062) = true := by decide +kernel

theorem entered : Lift.Entry rule 24967 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,29,29⟩ 149 19 24967
    (Carrier.stop 150 schedule gridOrder062) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24967 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24967 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 147 [9, 20, 31, 42, 53, 63, 64, 65, 66, 67, 68, 69, 71, 72, 75, 76, 77, 78, 79, 81, 82, 86, 87, 89, 90, 91, 103, 111, 114, 118, 121, 122, 123, 124, 129, 130, 132, 134, 135, 139, 142, 143, 147]

theorem transferred : RawEntry witness split 24967 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24967 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24967 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24967) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24967+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=24967) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24967 frame ∧
      Highway (fun i => orbit v (24967+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order062
