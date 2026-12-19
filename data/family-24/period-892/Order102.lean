import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder102 179 0xb00000100200300000100000000000100200300400000000100000100000100200300000000000000100000100200000100000100200000100000100000100200300000000000000000000100000000000100200300400500600000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 26 "" 16384 12020
#last_grid gridOrder102 runOrder102

namespace Order102
def rule := Lift.literal 178 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 125, 126, 127, 129, 130, 131, 132, 133, 134, 138, 140, 142, 145, 147, 150, 152, 153, 154, 155, 159, 161, 163, 164, 169, 170, 171, 173, 177]
def split : Second.Split 10 := ⟨1,0,3,6,8,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-13),.east⟩
def schedule := 0xb00000100200300000100000000000100200300400000000100000100000100200300000000000000100000100200000100000100200000100000100000100200300000000000000000000100000000000100200300400500600000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 125, 126, 127, 129, 130, 131, 132, 133, 134, 138, 140, 142, 145, 147, 150, 152, 153, 154, 155, 159, 161, 163, 164, 169, 170, 171, 173, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=178) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 125, 126, 127, 129, 130, 131, 132, 133, 134, 138, 140, 142, 145, 147, 150, 152, 153, 154, 155, 159, 161, 163, 164, 169, 170, 171, 173, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 12020 (start 26) gridOrder102 := runOrder102

theorem grid : Lift.gate 179 18 26 frame split 78706
    (Carrier.stop 179 schedule gridOrder102) = true := by decide +kernel

theorem entered : Lift.Entry rule 78706 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-19,46,46⟩ 178 26 78706
    (Carrier.stop 179 schedule gridOrder102) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 78706 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 78706 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 125, 126, 127, 129, 130, 131, 132, 133, 134, 138, 140, 142, 145, 147, 150, 152, 153, 154, 155, 159, 161, 163, 164, 169, 170, 171, 173, 177]

theorem transferred : RawEntry witness split 78706 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 78706 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 78706 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=78706) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (78706+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=78706) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 78706 frame ∧
      Highway (fun i => orbit v (78706+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order102
