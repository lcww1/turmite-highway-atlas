import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder116 146 0xb00000000100000000000000000000000100200000000100000000100200300000100000100200000100000100200000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 27 "" 16384 4259
#last_grid gridOrder116 runOrder116

namespace Order116
def rule := Lift.literal 145 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 117, 119, 122, 124, 128, 129, 131, 132, 135, 136, 137, 138, 139, 140, 141, 143, 144]
def split : Second.Split 10 := ⟨6,7,4,1,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000000100000000000000000000000100200000000100000000100200300000100000100200000100000100200000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 146 schedule :=
  Lift.checked (k:=145) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 117, 119, 122, 124, 128, 129, 131, 132, 135, 136, 137, 138, 139, 140, 141, 143, 144]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=145) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 117, 119, 122, 124, 128, 129, 131, 132, 135, 136, 137, 138, 139, 140, 141, 143, 144]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 146 schedule 4259 (start 27) gridOrder116 := runOrder116

theorem grid : Lift.gate 146 13 27 frame split 37487
    (Carrier.stop 146 schedule gridOrder116) = true := by decide +kernel

theorem entered : Lift.Entry rule 37487 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-16,42,33⟩ 145 27 37487
    (Carrier.stop 146 schedule gridOrder116) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37487 ≤ 145 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37487 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 144 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 117, 119, 122, 124, 128, 129, 131, 132, 135, 136, 137, 138, 139, 140, 141, 143, 144]

theorem transferred : RawEntry witness split 37487 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37487 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37487 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37487) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37487+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37487) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 145 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37487 frame ∧
      Highway (fun i => orbit v (37487+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=145) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order116
