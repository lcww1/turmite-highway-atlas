import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder273 100 0xb00c00d00e00000000000000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 1103
#last_grid gridOrder273 runOrder273

namespace Order273
def rule := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 94, 95]
def split : Second.Split 10 := ⟨2,6,9,5,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00d00e00000000000000100200300400000000100000000100200300400500600700800000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 100 schedule :=
  Lift.checked (k:=99) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 94, 95]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=99) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 94, 95]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 100 schedule 1103 (start 11) gridOrder273 := runOrder273

theorem grid : Lift.gate 100 13 11 frame split 12595
    (Carrier.stop 100 schedule gridOrder273) = true := by decide +kernel

theorem entered : Lift.Entry rule 12595 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,21,26⟩ 99 11 12595
    (Carrier.stop 100 schedule gridOrder273) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12595 ≤ 99 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 12595 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 95 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 83, 84, 86, 87, 92, 93, 94, 95]

theorem transferred : RawEntry witness split 12595 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 12595 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 12595 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=12595) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (12595+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=12595) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 99 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12595 frame ∧
      Highway (fun i => orbit v (12595+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=99) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order273
