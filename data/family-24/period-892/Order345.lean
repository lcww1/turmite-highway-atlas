import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder345 147 0xb00c00000000100200000000100000100000100200300000000000100200300400000000100200300000100200000100000000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5407
#last_grid gridOrder345 runOrder345

namespace Order345
def rule := Lift.literal 146 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 123, 124, 129, 130, 131, 135, 137, 139, 140, 143, 144]
def split : Second.Split 10 := ⟨3,4,4,4,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xb00c00000000100200000000100000100000100200300000000000100200300400000000100200300000100200000100000000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 123, 124, 129, 130, 131, 135, 137, 139, 140, 143, 144]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=146) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 123, 124, 129, 130, 131, 135, 137, 139, 140, 143, 144]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 5407 (start 21) gridOrder345 := runOrder345

theorem grid : Lift.gate 147 35 21 frame split 54835
    (Carrier.stop 147 schedule gridOrder345) = true := by decide +kernel

theorem entered : Lift.Entry rule 54835 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-40,41,58⟩ 146 21 54835
    (Carrier.stop 147 schedule gridOrder345) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54835 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54835 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 144 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 123, 124, 129, 130, 131, 135, 137, 139, 140, 143, 144]

theorem transferred : RawEntry witness split 54835 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54835 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54835 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=54835) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54835+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=54835) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54835 frame ∧
      Highway (fun i => orbit v (54835+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order345
