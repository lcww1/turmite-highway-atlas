import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder160 155 0xb00c00000100200300000000000000000100200300400000000100200300000000000000100000000100200300400500600000100200000100200300000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 23 "" 16384 4557
#last_grid gridOrder160 runOrder160

namespace Order160
def rule := Lift.literal 154 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 128, 129, 131, 132, 133, 134, 138, 139, 144, 145, 146, 147, 148, 152]
def split : Second.Split 10 := ⟨6,3,4,1,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00000100200300000000000000000100200300400000000100200300000000000000100000000100200300400500600000100200000100200300000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 128, 129, 131, 132, 133, 134, 138, 139, 144, 145, 146, 147, 148, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 128, 129, 131, 132, 133, 134, 138, 139, 144, 145, 146, 147, 148, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 4557 (start 23) gridOrder160 := runOrder160

theorem grid : Lift.gate 155 14 23 frame split 39743
    (Carrier.stop 155 schedule gridOrder160) = true := by decide +kernel

theorem entered : Lift.Entry rule 39743 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-17,40,36⟩ 154 23 39743
    (Carrier.stop 155 schedule gridOrder160) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39743 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39743 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 118, 121, 128, 129, 131, 132, 133, 134, 138, 139, 144, 145, 146, 147, 148, 152]

theorem transferred : RawEntry witness split 39743 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39743 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39743 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39743) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39743+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39743) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39743 frame ∧
      Highway (fun i => orbit v (39743+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order160
