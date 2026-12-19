import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder232 154 0xb00000000100000000100200000000100200000100200000000100000100000000100200300400000000000100200300400000100000000000100200300000000100000100200300400500600700800900000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 3322
#last_grid gridOrder232 runOrder232

namespace Order232
def rule := Lift.literal 153 [10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 111, 112, 116, 117, 118, 120, 125, 126, 127, 132, 133, 135, 137, 138, 141, 144, 145, 148, 149, 151, 152]
def split : Second.Split 10 := ⟨5,5,9,2,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xb00000000100000000100200000000100200000100200000000100000100000000100200300400000000000100200300400000100000000000100200300000000100000100200300400500600700800900000000100000000100200000000100000000000100200300000000000000100200300000100000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 111, 112, 116, 117, 118, 120, 125, 126, 127, 132, 133, 135, 137, 138, 141, 144, 145, 148, 149, 151, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=153) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 111, 112, 116, 117, 118, 120, 125, 126, 127, 132, 133, 135, 137, 138, 141, 144, 145, 148, 149, 151, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 3322 (start 12) gridOrder232 := runOrder232

theorem grid : Lift.gate 154 26 12 frame split 28158
    (Carrier.stop 154 schedule gridOrder232) = true := by decide +kernel

theorem entered : Lift.Entry rule 28158 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-19,31,34⟩ 153 12 28158
    (Carrier.stop 154 schedule gridOrder232) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28158 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28158 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [10, 22, 34, 46, 58, 69, 70, 71, 74, 76, 80, 81, 82, 83, 87, 88, 89, 91, 92, 95, 96, 98, 99, 109, 111, 112, 116, 117, 118, 120, 125, 126, 127, 132, 133, 135, 137, 138, 141, 144, 145, 148, 149, 151, 152]

theorem transferred : RawEntry witness split 28158 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28158 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28158 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28158) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28158+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=28158) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28158 frame ∧
      Highway (fun i => orbit v (28158+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order232
