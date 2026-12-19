import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder253 134 0xb00c00d00e00f01001101201301401500000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00000000000000100000100200000100200000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1357
#last_grid gridOrder253 runOrder253

namespace Order253
def rule := Lift.literal 133 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 93, 94, 95, 110, 122]
def split : Second.Split 10 := ⟨5,3,10,2,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00d00e00f01001101201301401500000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00000000000000100000100200000100200000100000100000000100200300400000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 93, 94, 95, 110, 122]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=133) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 93, 94, 95, 110, 122]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 1357 (start 11) gridOrder253 := runOrder253

theorem grid : Lift.gate 134 13 11 frame split 14179
    (Carrier.stop 134 schedule gridOrder253) = true := by decide +kernel

theorem entered : Lift.Entry rule 14179 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,25,24⟩ 133 11 14179
    (Carrier.stop 134 schedule gridOrder253) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14179 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14179 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 79, 80, 82, 84, 87, 90, 92, 93, 94, 95]

theorem transferred : RawEntry witness split 14179 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14179 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14179 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14179) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14179+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=14179) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14179 frame ∧
      Highway (fun i => orbit v (14179+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order253
