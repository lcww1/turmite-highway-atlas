import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder363 116 0xb00c00d00000100200300400000000100200000100200000000000000100000000100000100000000100200000000000000100200300000000100200300400500000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 12 "" 16384 1849
#last_grid gridOrder363 runOrder363

namespace Order363
def rule := Lift.literal 115 [10, 22, 34, 46, 58, 69, 70, 72, 78, 79, 83, 84, 85, 86, 89, 90, 92, 94, 95, 97, 98, 99, 100, 103, 106, 107, 112]
def split : Second.Split 10 := ⟨4,2,10,3,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00d00000100200300400000000100200000100200000000000000100000000100000100000000100200000000000000100200300000000100200300400500000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 116 schedule :=
  Lift.checked (k:=115) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 78, 79, 83, 84, 85, 86, 89, 90, 92, 94, 95, 97, 98, 99, 100, 103, 106, 107, 112]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=115) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 78, 79, 83, 84, 85, 86, 89, 90, 92, 94, 95, 97, 98, 99, 100, 103, 106, 107, 112]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 116 schedule 1849 (start 12) gridOrder363 := runOrder363

theorem grid : Lift.gate 116 13 12 frame split 19955
    (Carrier.stop 116 schedule gridOrder363) = true := by decide +kernel

theorem entered : Lift.Entry rule 19955 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,26,31⟩ 115 12 19955
    (Carrier.stop 116 schedule gridOrder363) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19955 ≤ 115 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19955 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 112 [10, 22, 34, 46, 58, 69, 70, 72, 78, 79, 83, 84, 85, 86, 89, 90, 92, 94, 95, 97, 98, 99, 100, 103, 106, 107, 112]

theorem transferred : RawEntry witness split 19955 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19955 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19955 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=19955) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19955+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=19955) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 115 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19955 frame ∧
      Highway (fun i => orbit v (19955+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=115) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order363
