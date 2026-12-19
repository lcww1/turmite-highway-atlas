import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder101 173 0xb00c00d00e00f01000000000000000000000000100200300400000100000100200300000100200000000000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 6804
#last_grid gridOrder101 runOrder101

namespace Order101
def rule := Lift.literal 172 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 144, 145, 146, 149, 153, 155, 160, 161, 162, 163, 164, 165, 166]
def split : Second.Split 10 := ⟨6,8,8,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0xb00c00d00e00f01000000000000000000000000100200300400000100000100200300000100200000000000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 173 schedule :=
  Lift.checked (k:=172) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 144, 145, 146, 149, 153, 155, 160, 161, 162, 163, 164, 165, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=172) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 144, 145, 146, 149, 153, 155, 160, 161, 162, 163, 164, 165, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 173 schedule 6804 (start 14) gridOrder101 := runOrder101

theorem grid : Lift.gate 173 13 14 frame split 43441
    (Carrier.stop 173 schedule gridOrder101) = true := by decide +kernel

theorem entered : Lift.Entry rule 43441 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-17,27,42⟩ 172 14 43441
    (Carrier.stop 173 schedule gridOrder101) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43441 ≤ 172 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43441 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 144, 145, 146, 149, 153, 155, 160, 161, 162, 163, 164, 165, 166]

theorem transferred : RawEntry witness split 43441 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43441 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43441 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=43441) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43441+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=43441) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 172 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43441 frame ∧
      Highway (fun i => orbit v (43441+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=172) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order101
