import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder062 173 0xb00000000000000100000000100000000100200000000100000000000100200300400000000000100000100200000000100200300000100200000000100200000000000100000000100200000100000100200300000100200300400500000000000100000100200300400500600700800000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 10104
#last_grid gridOrder062 runOrder062

namespace Order062
def rule := Lift.literal 172 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 106, 108, 109, 110, 116, 120, 122, 125, 126, 128, 129, 130, 133, 134, 137, 141, 142, 145, 147, 148, 149, 154, 155, 156, 158, 159, 162, 163, 165, 166, 168, 169, 170, 171]
def split : Second.Split 10 := ⟨7,3,3,0,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-13),.east⟩
def schedule := 0xb00000000000000100000000100000000100200000000100000000000100200300400000000000100000100200000000100200300000100200000000100200000000000100000000100200000100000100200300000100200300400500000000000100000100200300400500600700800000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 173 schedule :=
  Lift.checked (k:=172) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 106, 108, 109, 110, 116, 120, 122, 125, 126, 128, 129, 130, 133, 134, 137, 141, 142, 145, 147, 148, 149, 154, 155, 156, 158, 159, 162, 163, 165, 166, 168, 169, 170, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=172) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 106, 108, 109, 110, 116, 120, 122, 125, 126, 128, 129, 130, 133, 134, 137, 141, 142, 145, 147, 148, 149, 154, 155, 156, 158, 159, 162, 163, 165, 166, 168, 169, 170, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 173 schedule 10104 (start 19) gridOrder062 := runOrder062

theorem grid : Lift.gate 173 15 19 frame split 65230
    (Carrier.stop 173 schedule gridOrder062) = true := by decide +kernel

theorem entered : Lift.Entry rule 65230 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-16,45,36⟩ 172 19 65230
    (Carrier.stop 173 schedule gridOrder062) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65230 ≤ 172 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65230 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 106, 108, 109, 110, 116, 120, 122, 125, 126, 128, 129, 130, 133, 134, 137, 141, 142, 145, 147, 148, 149, 154, 155, 156, 158, 159, 162, 163, 165, 166, 168, 169, 170, 171]

theorem transferred : RawEntry witness split 65230 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65230 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65230 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=65230) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65230+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=65230) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 172 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65230 frame ∧
      Highway (fun i => orbit v (65230+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=172) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order062
