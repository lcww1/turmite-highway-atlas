import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder217 164 0xb00000000100000100200000100200000000000100000100200300000100000000100000100000000100000100200300000100000100200300000100000000100000100000000000000100000000000000100200300400500600700800900a00b00000100200000100200000000100000000100200300000000100200300000000100200000100200300400000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 24 "" 16384 4596
#last_grid gridOrder217 runOrder217

namespace Order217
def rule := Lift.literal 163 [10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98, 110, 111, 112, 113, 115, 116, 117, 118, 120, 122, 123, 125, 129, 131, 135, 137, 138, 140, 142, 143, 145, 149, 151, 152, 153, 156, 159, 161, 162]
def split : Second.Split 10 := ⟨2,1,8,5,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xb00000000100000100200000100200000000000100000100200300000100000000100000100000000100000100200300000100000100200300000100000000100000100000000000000100000000000000100200300400500600700800900a00b00000100200000100200000000100000000100200300000000100200300000000100200000100200300400000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98, 110, 111, 112, 113, 115, 116, 117, 118, 120, 122, 123, 125, 129, 131, 135, 137, 138, 140, 142, 143, 145, 149, 151, 152, 153, 156, 159, 161, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=163) (rs:=[10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98, 110, 111, 112, 113, 115, 116, 117, 118, 120, 122, 123, 125, 129, 131, 135, 137, 138, 140, 142, 143, 145, 149, 151, 152, 153, 156, 159, 161, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 4596 (start 24) gridOrder217 := runOrder217

theorem grid : Lift.gate 164 13 24 frame split 41381
    (Carrier.stop 164 schedule gridOrder217) = true := by decide +kernel

theorem entered : Lift.Entry rule 41381 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-15,40,39⟩ 163 24 41381
    (Carrier.stop 164 schedule gridOrder217) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41381 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41381 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [10, 22, 34, 46, 58, 69, 70, 75, 78, 79, 83, 84, 88, 89, 91, 92, 95, 98, 110, 111, 112, 113, 115, 116, 117, 118, 120, 122, 123, 125, 129, 131, 135, 137, 138, 140, 142, 143, 145, 149, 151, 152, 153, 156, 159, 161, 162]

theorem transferred : RawEntry witness split 41381 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41381 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41381 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=41381) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41381+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=41381) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41381 frame ∧
      Highway (fun i => orbit v (41381+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order217
