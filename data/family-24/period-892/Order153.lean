import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder153 174 0xb00000000100200000000000100000100000000000100000000000000000100200300400500000100000000000000100200300000100200000000100200300400500600700000100000100000100000100000000100200300400500600700000100200300400500600700800900a00b00c00d00000100000100200300000100200300400000000100000100200000000000000100200300400000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 8411
#last_grid gridOrder153 runOrder153

namespace Order153
def rule := Lift.literal 173 [10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 118, 119, 121, 123, 125, 127, 135, 136, 139, 143, 144, 145, 146, 148, 154, 155, 156, 157, 158, 160, 161, 162, 164, 166, 167, 168, 171, 172]
def split : Second.Split 10 := ⟨6,4,0,1,4,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00000000100200000000000100000100000000000100000000000000000100200300400500000100000000000000100200300000100200000000100200300400500600700000100000100000100000100000000100200300400500600700000100200300400500600700800900a00b00c00d00000100000100200300000100200300400000000100000100200000000000000100200300400000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 118, 119, 121, 123, 125, 127, 135, 136, 139, 143, 144, 145, 146, 148, 154, 155, 156, 157, 158, 160, 161, 162, 164, 166, 167, 168, 171, 172]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=173) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 118, 119, 121, 123, 125, 127, 135, 136, 139, 143, 144, 145, 146, 148, 154, 155, 156, 157, 158, 160, 161, 162, 164, 166, 167, 168, 171, 172]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 8411 (start 21) gridOrder153 := runOrder153

theorem grid : Lift.gate 174 14 21 frame split 63643
    (Carrier.stop 174 schedule gridOrder153) = true := by decide +kernel

theorem entered : Lift.Entry rule 63643 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,41,47⟩ 173 21 63643
    (Carrier.stop 174 schedule gridOrder153) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63643 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63643 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 172 [10, 22, 34, 46, 58, 69, 70, 71, 76, 77, 78, 79, 82, 84, 85, 90, 94, 96, 110, 118, 119, 121, 123, 125, 127, 135, 136, 139, 143, 144, 145, 146, 148, 154, 155, 156, 157, 158, 160, 161, 162, 164, 166, 167, 168, 171, 172]

theorem transferred : RawEntry witness split 63643 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63643 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63643 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63643) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63643+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=63643) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63643 frame ∧
      Highway (fun i => orbit v (63643+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order153
