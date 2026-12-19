import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder092 152 0xb00000000000100000100000100200300400000000100000100000100000100000000000000100000000100000100000000100200000100000000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 4340
#last_grid gridOrder092 runOrder092

namespace Order092
def rule := Lift.literal 151 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 124, 125, 127, 128, 129, 130, 132, 134, 136, 138, 139, 144, 146, 148, 149, 150]
def split : Second.Split 10 := ⟨7,0,6,0,8,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xb00000000000100000100000100200300400000000100000100000100000100000000000000100000000100000100000000100200000100000000000000100000000000100200000000000000100200300000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 124, 125, 127, 128, 129, 130, 132, 134, 136, 138, 139, 144, 146, 148, 149, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=151) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 124, 125, 127, 128, 129, 130, 132, 134, 136, 138, 139, 144, 146, 148, 149, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 4340 (start 21) gridOrder092 := runOrder092

theorem grid : Lift.gate 152 19 21 frame split 37001
    (Carrier.stop 152 schedule gridOrder092) = true := by decide +kernel

theorem entered : Lift.Entry rule 37001 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-23,36,39⟩ 151 21 37001
    (Carrier.stop 152 schedule gridOrder092) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37001 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37001 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 101, 102, 103, 104, 107, 108, 109, 111, 112, 113, 114, 116, 119, 120, 122, 124, 125, 127, 128, 129, 130, 132, 134, 136, 138, 139, 144, 146, 148, 149, 150]

theorem transferred : RawEntry witness split 37001 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37001 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37001 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37001) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37001+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37001) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37001 frame ∧
      Highway (fun i => orbit v (37001+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order092
