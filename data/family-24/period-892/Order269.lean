import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder269 196 0xb00000000100000100200300400500000000100200300000000100200000000100000100200300000000100200300400500600000100200000100200300000000100200000100200000000000100000000100200300400000000000100000000100000000000000000000000000100000100200300000100200300400000000000100000100000100200300000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 10341
#last_grid gridOrder269 runOrder269

namespace Order269
def rule := Lift.literal 195 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 106, 108, 110, 111, 112, 117, 121, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 142, 143, 145, 146, 147, 150, 153, 154, 158, 161, 168, 169, 173, 175, 176, 179, 180, 184, 185, 191, 193, 194]
def split : Second.Split 10 := ⟨5,2,5,2,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,15),.west⟩
def schedule := 0xb00000000100000100200300400500000000100200300000000100200000000100000100200300000000100200300400500600000100200000100200300000000100200000100200000000000100000000100200300400000000000100000000100000000000000000000000000100000100200300000100200300400000000000100000100000100200300000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 106, 108, 110, 111, 112, 117, 121, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 142, 143, 145, 146, 147, 150, 153, 154, 158, 161, 168, 169, 173, 175, 176, 179, 180, 184, 185, 191, 193, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=195) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 106, 108, 110, 111, 112, 117, 121, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 142, 143, 145, 146, 147, 150, 153, 154, 158, 161, 168, 169, 173, 175, 176, 179, 180, 184, 185, 191, 193, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 10341 (start 20) gridOrder269 := runOrder269

theorem grid : Lift.gate 196 15 20 frame split 60766
    (Carrier.stop 196 schedule gridOrder269) = true := by decide +kernel

theorem entered : Lift.Entry rule 60766 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-19,41,38⟩ 195 20 60766
    (Carrier.stop 196 schedule gridOrder269) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60766 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60766 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 106, 108, 110, 111, 112, 117, 121, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 142, 143, 145, 146, 147, 150, 153, 154, 158, 161, 168, 169, 173, 175, 176, 179, 180, 184, 185, 191, 193, 194]

theorem transferred : RawEntry witness split 60766 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60766 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60766 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=60766) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60766+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=60766) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60766 frame ∧
      Highway (fun i => orbit v (60766+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order269
