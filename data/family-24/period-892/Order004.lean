import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder004 139 0xb00000100200000000100200000100000000000100000100000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3774
#last_grid gridOrder004 runOrder004

namespace Order004
def rule := Lift.literal 138 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 124, 126, 127, 128, 130, 133, 134, 137]
def split : Second.Split 10 := ⟨7,8,6,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xb00000100200000000100200000100000000000100000100000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 139 schedule :=
  Lift.checked (k:=138) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 124, 126, 127, 128, 130, 133, 134, 137]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=138) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 124, 126, 127, 128, 130, 133, 134, 137]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 139 schedule 3774 (start 21) gridOrder004 := runOrder004

theorem grid : Lift.gate 139 13 21 frame split 30013
    (Carrier.stop 139 schedule gridOrder004) = true := by decide +kernel

theorem entered : Lift.Entry rule 30013 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,33,32⟩ 138 21 30013
    (Carrier.stop 139 schedule gridOrder004) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30013 ≤ 138 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30013 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 137 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 124, 126, 127, 128, 130, 133, 134, 137]

theorem transferred : RawEntry witness split 30013 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30013 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30013 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=30013) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30013+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=30013) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 138 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30013 frame ∧
      Highway (fun i => orbit v (30013+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=138) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order004
