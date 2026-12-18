import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder135 171 0xa00b00c00d00000000100200000100000100000100000000100200300400000000100200000100200000100200000000000100200300400500600700800000100000100000000100000000100200000000100000100000000100000100200000000000000100200300000100200300400500600000100000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 15 "" 16384 9979
#last_grid gridOrder135 runOrder135

namespace Order135
def rule := Lift.literal 170 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 113, 115, 117, 118, 121, 122, 124, 125, 127, 129, 138, 139, 140, 143, 146, 149, 150, 155, 156, 158, 160, 162, 165, 166]
def split : Second.Split 9 := ⟨5,2,4,1,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xa00b00c00d00000000100200000100000100000100000000100200300400000000100200000100200000100200000000000100200300400500600700800000100000100000000100000000100200000000100000100000000100000100200000000000000100200300000100200300400500600000100000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 113, 115, 117, 118, 121, 122, 124, 125, 127, 129, 138, 139, 140, 143, 146, 149, 150, 155, 156, 158, 160, 162, 165, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=170) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 113, 115, 117, 118, 121, 122, 124, 125, 127, 129, 138, 139, 140, 143, 146, 149, 150, 155, 156, 158, 160, 162, 165, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 9979 (start 15) gridOrder135 := runOrder135

theorem grid : Lift.gate 171 25 15 frame split 70811
    (Carrier.stop 171 schedule gridOrder135) = true := by decide +kernel

theorem entered : Lift.Entry rule 70811 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-30,41,56⟩ 170 15 70811
    (Carrier.stop 171 schedule gridOrder135) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70811 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70811 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 93, 100, 104, 105, 106, 107, 110, 112, 113, 115, 117, 118, 121, 122, 124, 125, 127, 129, 138, 139, 140, 143, 146, 149, 150, 155, 156, 158, 160, 162, 165, 166]

theorem transferred : RawEntry witness split 70811 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70811 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70811 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=70811) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70811+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=70811) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70811 frame ∧
      Highway (fun i => orbit v (70811+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order135
