import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder320 150 0xb00c00d00000000000000000000100200000100200000100000100000000000000000000100200000100000100200300400000100200000100200300400000100200300400000000100000000000000000100200300000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 4521
#last_grid gridOrder320 runOrder320

namespace Order320
def rule := Lift.literal 149 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 96, 97, 98, 99, 100, 102, 103, 108, 113, 116, 121, 123, 126, 127, 128, 129, 130, 131, 133, 135, 138, 141, 142, 143, 144, 145, 146]
def split : Second.Split 10 := ⟨4,6,9,3,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xb00c00d00000000000000000000100200000100200000100000100000000000000000000100200000100000100200300400000100200000100200300400000100200300400000000100000000000000000100200300000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 96, 97, 98, 99, 100, 102, 103, 108, 113, 116, 121, 123, 126, 127, 128, 129, 130, 131, 133, 135, 138, 141, 142, 143, 144, 145, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=149) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 96, 97, 98, 99, 100, 102, 103, 108, 113, 116, 121, 123, 126, 127, 128, 129, 130, 131, 133, 135, 138, 141, 142, 143, 144, 145, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 4521 (start 17) gridOrder320 := runOrder320

theorem grid : Lift.gate 150 14 17 frame split 35111
    (Carrier.stop 150 schedule gridOrder320) = true := by decide +kernel

theorem entered : Lift.Entry rule 35111 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-21,32,33⟩ 149 17 35111
    (Carrier.stop 150 schedule gridOrder320) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35111 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35111 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 96, 97, 98, 99, 100, 102, 103, 108, 113, 116, 121, 123, 126, 127, 128, 129, 130, 131, 133, 135, 138, 141, 142, 143, 144, 145, 146]

theorem transferred : RawEntry witness split 35111 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35111 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35111 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=35111) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35111+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=35111) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35111 frame ∧
      Highway (fun i => orbit v (35111+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order320
