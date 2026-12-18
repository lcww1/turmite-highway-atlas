import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder133 175 0xa00b00c00d00e00f01000000000000000100000100000000000100200000000100200000100000100200300400500000100200300000000100200000000000100000000000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 7940
#last_grid gridOrder133 runOrder133

namespace Order133
def rule := Lift.literal 174 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 151, 154, 155, 158, 159, 160, 162, 164, 165, 166, 167]
def split : Second.Split 9 := ⟨1,5,3,5,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00b00c00d00e00f01000000000000000100000100000000000100200000000100200000100000100200300400500000100200300000000100200000000000100000000000000100200000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 151, 154, 155, 158, 159, 160, 162, 164, 165, 166, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=174) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 151, 154, 155, 158, 159, 160, 162, 164, 165, 166, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 7940 (start 21) gridOrder133 := runOrder133

theorem grid : Lift.gate 175 22 21 frame split 55927
    (Carrier.stop 175 schedule gridOrder133) = true := by decide +kernel

theorem entered : Lift.Entry rule 55927 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,42,41⟩ 174 21 55927
    (Carrier.stop 175 schedule gridOrder133) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55927 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55927 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 128, 129, 130, 131, 133, 134, 135, 138, 139, 143, 149, 151, 154, 155, 158, 159, 160, 162, 164, 165, 166, 167]

theorem transferred : RawEntry witness split 55927 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55927 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55927 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55927) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55927+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55927) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55927 frame ∧
      Highway (fun i => orbit v (55927+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order133
