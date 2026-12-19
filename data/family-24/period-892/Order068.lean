import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder068 162 0xb00c00000000100200300400000000100000100000000000000100200000000000100000000100000100200000000000100000000100000000000100000000000100200300400500600000000100200300000100000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 2995
#last_grid gridOrder068 runOrder068

namespace Order068
def rule := Lift.literal 161 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 112, 119, 120, 121, 123, 124, 125, 127, 128, 130, 131, 132, 135, 137, 138, 140, 141, 142, 145, 146, 147, 148, 150, 152, 153, 158, 159]
def split : Second.Split 10 := ⟨0,6,2,7,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xb00c00000000100200300400000000100000100000000000000100200000000000100000000100000100200000000000100000000100000000000100000000000100200300400500600000000100200300000100000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 112, 119, 120, 121, 123, 124, 125, 127, 128, 130, 131, 132, 135, 137, 138, 140, 141, 142, 145, 146, 147, 148, 150, 152, 153, 158, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=161) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 112, 119, 120, 121, 123, 124, 125, 127, 128, 130, 131, 132, 135, 137, 138, 140, 141, 142, 145, 146, 147, 148, 150, 152, 153, 158, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 2995 (start 18) gridOrder068 := runOrder068

theorem grid : Lift.gate 162 13 18 frame split 24583
    (Carrier.stop 162 schedule gridOrder068) = true := by decide +kernel

theorem entered : Lift.Entry rule 24583 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-14,29,27⟩ 161 18 24583
    (Carrier.stop 162 schedule gridOrder068) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24583 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24583 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 111, 112, 119, 120, 121, 123, 124, 125, 127, 128, 130, 131, 132, 135, 137, 138, 140, 141, 142, 145, 146, 147, 148, 150, 152, 153, 158, 159]

theorem transferred : RawEntry witness split 24583 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24583 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24583 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24583) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24583+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24583) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24583 frame ∧
      Highway (fun i => orbit v (24583+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order068
