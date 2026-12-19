import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder392 144 0xb00c00d00e00f01001101201300000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00000100000100200300000100000000100000000100000000100000000000100000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5490
#last_grid gridOrder392 runOrder392

namespace Order392
def rule := Lift.literal 143 [10, 22, 34, 46, 58, 70, 73, 74, 76, 77, 78, 80, 81, 83, 84, 86, 87, 89, 93, 95, 110, 122, 134]
def split : Second.Split 10 := ⟨3,8,7,4,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-1),.east⟩
def schedule := 0xb00c00d00e00f01001101201300000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00000100000100200300000100000000100000000100000000100000000000100000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 144 schedule :=
  Lift.checked (k:=143) (rs:=[10, 22, 34, 46, 58, 70, 73, 74, 76, 77, 78, 80, 81, 83, 84, 86, 87, 89, 93, 95, 110, 122, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=143) (rs:=[10, 22, 34, 46, 58, 70, 73, 74, 76, 77, 78, 80, 81, 83, 84, 86, 87, 89, 93, 95, 110, 122, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 144 schedule 5490 (start 21) gridOrder392 := runOrder392

theorem grid : Lift.gate 144 28 21 frame split 49146
    (Carrier.stop 144 schedule gridOrder392) = true := by decide +kernel

theorem entered : Lift.Entry rule 49146 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-17,44,38⟩ 143 21 49146
    (Carrier.stop 144 schedule gridOrder392) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49146 ≤ 143 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49146 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 70, 73, 74, 76, 77, 78, 80, 81, 83, 84, 86, 87, 89, 93, 95]

theorem transferred : RawEntry witness split 49146 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49146 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49146 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=49146) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49146+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=49146) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 143 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49146 frame ∧
      Highway (fun i => orbit v (49146+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=143) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order392
