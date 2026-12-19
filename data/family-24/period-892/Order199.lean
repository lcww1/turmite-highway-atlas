import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder199 163 0xb00000100200300000100000100000000000000000000000100000000100000100200000100200300000000100000000000000000000000000100200300400000000000100200300400500600700000100200300400500600700800900a00b00000000000100000100000100000100200000100200000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 3314
#last_grid gridOrder199 runOrder199

namespace Order199
def rule := Lift.literal 162 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 94, 96, 97, 98, 110, 118, 119, 120, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 139, 142, 144, 145, 147, 148, 149, 150, 151, 152, 153, 155, 157, 161]
def split : Second.Split 10 := ⟨2,0,1,5,8,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xb00000100200300000100000100000000000000000000000100000000100000100200000100200300000000100000000000000000000000000100200300400000000000100200300400500600700000100200300400500600700800900a00b00000000000100000100000100000100200000100200000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 94, 96, 97, 98, 110, 118, 119, 120, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 139, 142, 144, 145, 147, 148, 149, 150, 151, 152, 153, 155, 157, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=162) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 94, 96, 97, 98, 110, 118, 119, 120, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 139, 142, 144, 145, 147, 148, 149, 150, 151, 152, 153, 155, 157, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 3314 (start 14) gridOrder199 := runOrder199

theorem grid : Lift.gate 163 13 14 frame split 30673
    (Carrier.stop 163 schedule gridOrder199) = true := by decide +kernel

theorem entered : Lift.Entry rule 30673 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-21,32,34⟩ 162 14 30673
    (Carrier.stop 163 schedule gridOrder199) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30673 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30673 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 94, 96, 97, 98, 110, 118, 119, 120, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 139, 142, 144, 145, 147, 148, 149, 150, 151, 152, 153, 155, 157, 161]

theorem transferred : RawEntry witness split 30673 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30673 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30673 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=30673) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30673+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=30673) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30673 frame ∧
      Highway (fun i => orbit v (30673+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order199
