import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder019 180 0xb00c00000100000000000100000100200000100200000000000100200300400000100000000100200300000000000100000000000000100200000000000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 7479
#last_grid gridOrder019 runOrder019

namespace Order019
def rule := Lift.literal 179 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 139, 140, 141, 144, 145, 146, 147, 149, 150, 151, 155, 156, 158, 163, 164, 165, 168, 171, 173, 174, 175, 177]
def split : Second.Split 10 := ⟨7,7,2,0,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00000100000000000100000100200000100200000000000100200300400000100000000100200300000000000100000000000000100200000000000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 139, 140, 141, 144, 145, 146, 147, 149, 150, 151, 155, 156, 158, 163, 164, 165, 168, 171, 173, 174, 175, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=179) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 139, 140, 141, 144, 145, 146, 147, 149, 150, 151, 155, 156, 158, 163, 164, 165, 168, 171, 173, 174, 175, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 7479 (start 14) gridOrder019 := runOrder019

theorem grid : Lift.gate 180 13 14 frame split 46727
    (Carrier.stop 180 schedule gridOrder019) = true := by decide +kernel

theorem entered : Lift.Entry rule 46727 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-18,28,43⟩ 179 14 46727
    (Carrier.stop 180 schedule gridOrder019) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46727 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46727 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 134, 139, 140, 141, 144, 145, 146, 147, 149, 150, 151, 155, 156, 158, 163, 164, 165, 168, 171, 173, 174, 175, 177]

theorem transferred : RawEntry witness split 46727 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46727 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46727 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=46727) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46727+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=46727) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46727 frame ∧
      Highway (fun i => orbit v (46727+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order019
