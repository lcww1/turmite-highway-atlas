import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder213 188 0xb00c00000000100000000000100200300000100200000100200300400500000100200000000000000100200000000000100000000100200000000100200000000100200300400000100000000000100000100200000100200300400500000000000100200300400500000000000100200300000000100200000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 29 "" 16384 10033
#last_grid gridOrder213 runOrder213

namespace Order213
def rule := Lift.literal 187 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 123, 124, 125, 131, 134, 136, 137, 138, 140, 145, 146, 149, 150, 153, 154, 156, 157, 158, 161, 162, 163, 164, 167, 173, 176, 180, 181, 182, 184, 185]
def split : Second.Split 10 := ⟨2,1,4,5,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-19),.south⟩
def schedule := 0xb00c00000000100000000000100200300000100200000100200300400500000100200000000000000100200000000000100000000100200000000100200000000100200300400000100000000000100000100200000100200300400500000000000100200300400500000000000100200300000000100200000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 123, 124, 125, 131, 134, 136, 137, 138, 140, 145, 146, 149, 150, 153, 154, 156, 157, 158, 161, 162, 163, 164, 167, 173, 176, 180, 181, 182, 184, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=187) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 123, 124, 125, 131, 134, 136, 137, 138, 140, 145, 146, 149, 150, 153, 154, 156, 157, 158, 161, 162, 163, 164, 167, 173, 176, 180, 181, 182, 184, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 10033 (start 29) gridOrder213 := runOrder213

theorem grid : Lift.gate 188 13 29 frame split 61783
    (Carrier.stop 188 schedule gridOrder213) = true := by decide +kernel

theorem entered : Lift.Entry rule 61783 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-20,45,44⟩ 187 29 61783
    (Carrier.stop 188 schedule gridOrder213) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61783 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61783 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 185 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 123, 124, 125, 131, 134, 136, 137, 138, 140, 145, 146, 149, 150, 153, 154, 156, 157, 158, 161, 162, 163, 164, 167, 173, 176, 180, 181, 182, 184, 185]

theorem transferred : RawEntry witness split 61783 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61783 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61783 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=61783) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61783+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=61783) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61783 frame ∧
      Highway (fun i => orbit v (61783+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order213
