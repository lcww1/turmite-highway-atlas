import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder189 176 0xb00000100000100000100200000100000100000100200300400000000000100200300400500000100200000100200000000000100200300400500600700000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 6691
#last_grid gridOrder189 runOrder189

namespace Order189
def rule := Lift.literal 175 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 143, 144, 147, 150, 156, 157, 158, 163, 165, 167, 170, 172, 174]
def split : Second.Split 10 := ⟨1,8,2,6,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00000100000100000100200000100000100000100200300400000000000100200300400500000100200000100200000000000100200300400500600700000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 143, 144, 147, 150, 156, 157, 158, 163, 165, 167, 170, 172, 174]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=175) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 143, 144, 147, 150, 156, 157, 158, 163, 165, 167, 170, 172, 174]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 6691 (start 14) gridOrder189 := runOrder189

theorem grid : Lift.gate 176 13 14 frame split 44743
    (Carrier.stop 176 schedule gridOrder189) = true := by decide +kernel

theorem entered : Lift.Entry rule 44743 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-18,30,42⟩ 175 14 44743
    (Carrier.stop 176 schedule gridOrder189) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44743 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44743 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 174 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 142, 143, 144, 147, 150, 156, 157, 158, 163, 165, 167, 170, 172, 174]

theorem transferred : RawEntry witness split 44743 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44743 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44743 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44743) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44743+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44743) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44743 frame ∧
      Highway (fun i => orbit v (44743+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order189
