import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder106 163 0xb00000000000100200000000000100000100200300400500000000000100200300000100000100200300000000000000000000100000000000100200300400500600000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 9146
#last_grid gridOrder106 runOrder106

namespace Order106
def rule := Lift.literal 162 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 125, 126, 127, 129, 130, 131, 132, 133, 134, 138, 140, 144, 145, 146, 152, 154, 155, 156, 159, 160, 161]
def split : Second.Split 10 := ⟨6,8,3,1,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-11),.east⟩
def schedule := 0xb00000000000100200000000000100000100200300400500000000000100200300000100000100200300000000000000000000100000000000100200300400500600000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 125, 126, 127, 129, 130, 131, 132, 133, 134, 138, 140, 144, 145, 146, 152, 154, 155, 156, 159, 160, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=162) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 125, 126, 127, 129, 130, 131, 132, 133, 134, 138, 140, 144, 145, 146, 152, 154, 155, 156, 159, 160, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 9146 (start 21) gridOrder106 := runOrder106

theorem grid : Lift.gate 163 22 21 frame split 62746
    (Carrier.stop 163 schedule gridOrder106) = true := by decide +kernel

theorem entered : Lift.Entry rule 62746 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,41,46⟩ 162 21 62746
    (Carrier.stop 163 schedule gridOrder106) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62746 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62746 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 125, 126, 127, 129, 130, 131, 132, 133, 134, 138, 140, 144, 145, 146, 152, 154, 155, 156, 159, 160, 161]

theorem transferred : RawEntry witness split 62746 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62746 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62746 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=62746) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62746+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=62746) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62746 frame ∧
      Highway (fun i => orbit v (62746+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order106
