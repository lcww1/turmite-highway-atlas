import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder095 169 0xb00c00000000000100000000000100200000000000000100200300400000000000100000100200000000100200300000100200000000100200000000000100000000100200000100000100200300000100200300400500000000000100000100200300400500600700800000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 9695
#last_grid gridOrder095 runOrder095

namespace Order095
def rule := Lift.literal 168 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 106, 108, 109, 110, 116, 120, 122, 125, 126, 128, 129, 130, 133, 134, 137, 141, 142, 145, 147, 148, 149, 154, 155, 156, 157, 160, 161, 162, 164, 165, 166]
def split : Second.Split 10 := ⟨0,8,7,7,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-12),.east⟩
def schedule := 0xb00c00000000000100000000000100200000000000000100200300400000000000100000100200000000100200300000100200000000100200000000000100000000100200000100000100200300000100200300400500000000000100000100200300400500600700800000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 106, 108, 109, 110, 116, 120, 122, 125, 126, 128, 129, 130, 133, 134, 137, 141, 142, 145, 147, 148, 149, 154, 155, 156, 157, 160, 161, 162, 164, 165, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=168) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 106, 108, 109, 110, 116, 120, 122, 125, 126, 128, 129, 130, 133, 134, 137, 141, 142, 145, 147, 148, 149, 154, 155, 156, 157, 160, 161, 162, 164, 165, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 9695 (start 19) gridOrder095 := runOrder095

theorem grid : Lift.gate 169 17 19 frame split 63616
    (Carrier.stop 169 schedule gridOrder095) = true := by decide +kernel

theorem entered : Lift.Entry rule 63616 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,45,37⟩ 168 19 63616
    (Carrier.stop 169 schedule gridOrder095) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63616 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63616 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 106, 108, 109, 110, 116, 120, 122, 125, 126, 128, 129, 130, 133, 134, 137, 141, 142, 145, 147, 148, 149, 154, 155, 156, 157, 160, 161, 162, 164, 165, 166]

theorem transferred : RawEntry witness split 63616 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63616 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63616 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63616) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63616+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63616) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63616 frame ∧
      Highway (fun i => orbit v (63616+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order095
