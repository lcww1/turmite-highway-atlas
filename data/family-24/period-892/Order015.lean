import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder015 150 0xb00000100200300000000000100000100000000000100200300400000100200300000000100000100000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 4450
#last_grid gridOrder015 runOrder015

namespace Order015
def rule := Lift.literal 149 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 124, 126, 127, 131, 136, 137, 138, 140, 142, 143, 144, 148]
def split : Second.Split 10 := ⟨7,7,6,0,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xb00000100200300000000000100000100000000000100200300400000100200300000000100000100000000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 124, 126, 127, 131, 136, 137, 138, 140, 142, 143, 144, 148]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=149) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 124, 126, 127, 131, 136, 137, 138, 140, 142, 143, 144, 148]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 4450 (start 21) gridOrder015 := runOrder015

theorem grid : Lift.gate 150 13 21 frame split 32909
    (Carrier.stop 150 schedule gridOrder015) = true := by decide +kernel

theorem entered : Lift.Entry rule 32909 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,33,35⟩ 149 21 32909
    (Carrier.stop 150 schedule gridOrder015) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 32909 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 32909 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 148 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 122, 124, 126, 127, 131, 136, 137, 138, 140, 142, 143, 144, 148]

theorem transferred : RawEntry witness split 32909 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 32909 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 32909 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32909) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (32909+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=32909) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 32909 frame ∧
      Highway (fun i => orbit v (32909+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order015
