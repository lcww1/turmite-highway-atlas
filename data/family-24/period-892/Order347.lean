import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder347 139 0xb00c00000000100200300000000100000000000100000100000000000100200300000000000100000000100200000100000000000000000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3292
#last_grid gridOrder347 runOrder347

namespace Order347
def rule := Lift.literal 138 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 111, 112, 114, 115, 116, 120, 121, 122, 124, 126, 127, 128, 130, 131, 135, 136]
def split : Second.Split 10 := ⟨3,4,6,4,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xb00c00000000100200300000000100000000000100000100000000000100200300000000000100000000100200000100000000000000000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 139 schedule :=
  Lift.checked (k:=138) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 111, 112, 114, 115, 116, 120, 121, 122, 124, 126, 127, 128, 130, 131, 135, 136]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=138) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 111, 112, 114, 115, 116, 120, 121, 122, 124, 126, 127, 128, 130, 131, 135, 136]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 139 schedule 3292 (start 21) gridOrder347 := runOrder347

theorem grid : Lift.gate 139 13 21 frame split 26577
    (Carrier.stop 139 schedule gridOrder347) = true := by decide +kernel

theorem entered : Lift.Entry rule 26577 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,35,29⟩ 138 21 26577
    (Carrier.stop 139 schedule gridOrder347) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26577 ≤ 138 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26577 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 136 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 111, 112, 114, 115, 116, 120, 121, 122, 124, 126, 127, 128, 130, 131, 135, 136]

theorem transferred : RawEntry witness split 26577 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26577 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26577 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26577) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26577+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=26577) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 138 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26577 frame ∧
      Highway (fun i => orbit v (26577+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=138) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order347
