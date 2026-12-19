import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder343 161 0xb00c00000000000000000000000100000000100200300400500000100000000100000100200300400000100000000100000100200000000100200000100000000000100200000100200300000100200300400500600700800900a00000100200000000100200000100200000100000100200300400000000100000000100000100000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 28 "" 16384 7033
#last_grid gridOrder343 runOrder343

namespace Order343
def rule := Lift.literal 160 [10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 114, 117, 118, 119, 121, 124, 125, 128, 130, 131, 133, 138, 140, 141, 143, 149, 150, 152, 153, 154, 155, 156, 157, 158]
def split : Second.Split 10 := ⟨4,4,8,3,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xb00c00000000000000000000000100000000100200300400500000100000000100000100200300400000100000000100000100200000000100200000100000000000100200000100200300000100200300400500600700800900a00000100200000000100200000100200000100000100200300400000000100000000100000100000100000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 114, 117, 118, 119, 121, 124, 125, 128, 130, 131, 133, 138, 140, 141, 143, 149, 150, 152, 153, 154, 155, 156, 157, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=160) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 114, 117, 118, 119, 121, 124, 125, 128, 130, 131, 133, 138, 140, 141, 143, 149, 150, 152, 153, 154, 155, 156, 157, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 7033 (start 28) gridOrder343 := runOrder343

theorem grid : Lift.gate 161 15 28 frame split 54540
    (Carrier.stop 161 schedule gridOrder343) = true := by decide +kernel

theorem entered : Lift.Entry rule 54540 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-19,45,31⟩ 160 28 54540
    (Carrier.stop 161 schedule gridOrder343) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54540 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54540 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 158 [10, 22, 34, 46, 58, 69, 70, 72, 74, 76, 78, 79, 81, 82, 87, 89, 92, 95, 96, 99, 110, 114, 117, 118, 119, 121, 124, 125, 128, 130, 131, 133, 138, 140, 141, 143, 149, 150, 152, 153, 154, 155, 156, 157, 158]

theorem transferred : RawEntry witness split 54540 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54540 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54540 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=54540) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54540+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=54540) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54540 frame ∧
      Highway (fun i => orbit v (54540+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order343
