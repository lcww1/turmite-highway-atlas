import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder324 154 0xb00000000000000100200300000000100000100000000000100000100200300400500600700000000000000100200300000100000100200000000000000000100200300400500600000100200000000100000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 6034
#last_grid gridOrder324 runOrder324

namespace Order324
def rule := Lift.literal 153 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 102, 105, 112, 113, 114, 115, 116, 119, 121, 125, 126, 127, 128, 136, 138, 139, 140, 142, 144, 145, 149, 150, 151, 152]
def split : Second.Split 10 := ⟨3,2,5,4,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,16),.west⟩
def schedule := 0xb00000000000000100200300000000100000100000000000100000100200300400500600700000000000000100200300000100000100200000000000000000100200300400500600000100200000000100000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 102, 105, 112, 113, 114, 115, 116, 119, 121, 125, 126, 127, 128, 136, 138, 139, 140, 142, 144, 145, 149, 150, 151, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 102, 105, 112, 113, 114, 115, 116, 119, 121, 125, 126, 127, 128, 136, 138, 139, 140, 142, 144, 145, 149, 150, 151, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 6034 (start 21) gridOrder324 := runOrder324

theorem grid : Lift.gate 154 15 21 frame split 48580
    (Carrier.stop 154 schedule gridOrder324) = true := by decide +kernel

theorem entered : Lift.Entry rule 48580 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-30,40,50⟩ 153 21 48580
    (Carrier.stop 154 schedule gridOrder324) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48580 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48580 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 102, 105, 112, 113, 114, 115, 116, 119, 121, 125, 126, 127, 128, 136, 138, 139, 140, 142, 144, 145, 149, 150, 151, 152]

theorem transferred : RawEntry witness split 48580 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48580 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48580 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=48580) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48580+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=48580) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48580 frame ∧
      Highway (fun i => orbit v (48580+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order324
