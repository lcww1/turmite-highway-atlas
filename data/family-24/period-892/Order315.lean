import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder315 155 0xb00c00000000100200300000100000000000000100000100200000000100000100000000100200300400500600000000100200000000000000000000100200300000000100200000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5821
#last_grid gridOrder315 runOrder315

namespace Order315
def rule := Lift.literal 154 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 131, 132, 134, 136, 137, 140, 142, 143, 144, 145, 147, 151, 152]
def split : Second.Split 10 := ⟨4,7,3,3,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xb00c00000000100200300000100000000000000100000100200000000100000100000000100200300400500600000000100200000000000000000000100200300000000100200000000000000100200000000100200000000000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 131, 132, 134, 136, 137, 140, 142, 143, 144, 145, 147, 151, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=154) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 131, 132, 134, 136, 137, 140, 142, 143, 144, 145, 147, 151, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 5821 (start 21) gridOrder315 := runOrder315

theorem grid : Lift.gate 155 13 21 frame split 39779
    (Carrier.stop 155 schedule gridOrder315) = true := by decide +kernel

theorem entered : Lift.Entry rule 39779 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,33,38⟩ 154 21 39779
    (Carrier.stop 155 schedule gridOrder315) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39779 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39779 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 96, 97, 100, 101, 104, 105, 106, 107, 110, 111, 115, 116, 117, 118, 119, 120, 123, 124, 131, 132, 134, 136, 137, 140, 142, 143, 144, 145, 147, 151, 152]

theorem transferred : RawEntry witness split 39779 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39779 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39779 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39779) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39779+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39779) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39779 frame ∧
      Highway (fun i => orbit v (39779+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order315
