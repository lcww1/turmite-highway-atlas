import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder130 148 0xb00000000100200000000000100200300400000000100000000000000100200000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2350
#last_grid gridOrder130 runOrder130

namespace Order130
def rule := Lift.literal 147 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 129, 130, 131, 132, 134, 135, 140, 141, 142, 145, 146]
def split : Second.Split 10 := ⟨6,6,1,1,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xb00000000100200000000000100200300400000000100000000000000100200000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000000100000100200000100000000000100000000000100200300400500000100000100200300000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 129, 130, 131, 132, 134, 135, 140, 141, 142, 145, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 129, 130, 131, 132, 134, 135, 140, 141, 142, 145, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 2350 (start 11) gridOrder130 := runOrder130

theorem grid : Lift.gate 148 16 11 frame split 23654
    (Carrier.stop 148 schedule gridOrder130) = true := by decide +kernel

theorem entered : Lift.Entry rule 23654 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,30,29⟩ 147 11 23654
    (Carrier.stop 148 schedule gridOrder130) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23654 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23654 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [10, 22, 34, 46, 58, 69, 70, 71, 75, 77, 83, 84, 85, 87, 88, 89, 91, 94, 96, 97, 98, 110, 122, 125, 126, 129, 130, 131, 132, 134, 135, 140, 141, 142, 145, 146]

theorem transferred : RawEntry witness split 23654 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23654 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23654 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23654) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23654+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=23654) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23654 frame ∧
      Highway (fun i => orbit v (23654+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order130
