import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder365 182 0xb00000000000100000100200000100000000000100000000000100200300000000100000000100000100000100200000100000100000100000100000100000100200300400000100000000000000100200300400000000100200000000000000100200300000100000100200300400000100200300400500600700000000100000100200300400500000000000000000100000100200000100200300400500600700000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 8987
#last_grid gridOrder365 runOrder365

namespace Order365
def rule := Lift.literal 181 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 84, 86, 87, 88, 89, 90, 96, 98, 99, 107, 112, 114, 118, 119, 120, 121, 124, 125, 130, 131, 132, 133, 135, 140, 142, 144, 146, 148, 150, 153, 155, 157, 158, 160, 161, 165, 166, 167, 169, 170, 171, 173, 176, 178, 179, 180]
def split : Second.Split 10 := ⟨3,6,2,4,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0xb00000000000100000100200000100000000000100000000000100200300000000100000000100000100000100200000100000100000100000100000100000100200300400000100000000000000100200300400000000100200000000000000100200300000100000100200300400000100200300400500600700000000100000100200300400500000000000000000100000100200000100200300400500600700000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 84, 86, 87, 88, 89, 90, 96, 98, 99, 107, 112, 114, 118, 119, 120, 121, 124, 125, 130, 131, 132, 133, 135, 140, 142, 144, 146, 148, 150, 153, 155, 157, 158, 160, 161, 165, 166, 167, 169, 170, 171, 173, 176, 178, 179, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=181) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 84, 86, 87, 88, 89, 90, 96, 98, 99, 107, 112, 114, 118, 119, 120, 121, 124, 125, 130, 131, 132, 133, 135, 140, 142, 144, 146, 148, 150, 153, 155, 157, 158, 160, 161, 165, 166, 167, 169, 170, 171, 173, 176, 178, 179, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 8987 (start 19) gridOrder365 := runOrder365

theorem grid : Lift.gate 182 24 19 frame split 71467
    (Carrier.stop 182 schedule gridOrder365) = true := by decide +kernel

theorem entered : Lift.Entry rule 71467 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-25,43,45⟩ 181 19 71467
    (Carrier.stop 182 schedule gridOrder365) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71467 ≤ 181 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71467 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 81, 84, 86, 87, 88, 89, 90, 96, 98, 99, 107, 112, 114, 118, 119, 120, 121, 124, 125, 130, 131, 132, 133, 135, 140, 142, 144, 146, 148, 150, 153, 155, 157, 158, 160, 161, 165, 166, 167, 169, 170, 171, 173, 176, 178, 179, 180]

theorem transferred : RawEntry witness split 71467 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71467 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71467 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=71467) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71467+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=71467) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 181 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71467 frame ∧
      Highway (fun i => orbit v (71467+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=181) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order365
