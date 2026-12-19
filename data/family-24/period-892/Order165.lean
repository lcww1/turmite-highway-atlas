import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder165 125 0xb00000100000100000000100000100200000100000100000100200300400500600700800900a00000000100200300000100000100000000000100000100000000100000100000000000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2348
#last_grid gridOrder165 runOrder165

namespace Order165
def rule := Lift.literal 124 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 87, 88, 89, 91, 93, 97, 98, 109, 111, 113, 116, 118, 119, 121, 123]
def split : Second.Split 10 := ⟨1,6,0,6,2,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xb00000100000100000000100000100200000100000100000100200300400500600700800900a00000000100200300000100000100000000000100000100000000100000100000000000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 125 schedule :=
  Lift.checked (k:=124) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 87, 88, 89, 91, 93, 97, 98, 109, 111, 113, 116, 118, 119, 121, 123]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=124) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 87, 88, 89, 91, 93, 97, 98, 109, 111, 113, 116, 118, 119, 121, 123]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 125 schedule 2348 (start 11) gridOrder165 := runOrder165

theorem grid : Lift.gate 125 13 11 frame split 22569
    (Carrier.stop 125 schedule gridOrder165) = true := by decide +kernel

theorem entered : Lift.Entry rule 22569 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,28,30⟩ 124 11 22569
    (Carrier.stop 125 schedule gridOrder165) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22569 ≤ 124 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22569 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 123 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 87, 88, 89, 91, 93, 97, 98, 109, 111, 113, 116, 118, 119, 121, 123]

theorem transferred : RawEntry witness split 22569 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22569 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22569 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22569) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22569+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22569) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 124 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22569 frame ∧
      Highway (fun i => orbit v (22569+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=124) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order165
