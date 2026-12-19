import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder377 130 0xb00c00d00e00f01001100000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000100200300400000000100000100000100200000000100000000100200300400000000100200000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 18 "" 16384 4658
#last_grid gridOrder377 runOrder377

namespace Order377
def rule := Lift.literal 129 [10, 22, 34, 46, 58, 69, 72, 73, 78, 79, 81, 82, 85, 87, 89, 90, 95, 97, 99, 110, 122]
def split : Second.Split 10 := ⟨3,7,3,4,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,21),.north⟩
def schedule := 0xb00c00d00e00f01001100000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000100200300400000000100000100000100200000000100000000100200300400000000100200000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 72, 73, 78, 79, 81, 82, 85, 87, 89, 90, 95, 97, 99, 110, 122]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=129) (rs:=[10, 22, 34, 46, 58, 69, 72, 73, 78, 79, 81, 82, 85, 87, 89, 90, 95, 97, 99, 110, 122]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 4658 (start 18) gridOrder377 := runOrder377

theorem grid : Lift.gate 130 14 18 frame split 44887
    (Carrier.stop 130 schedule gridOrder377) = true := by decide +kernel

theorem entered : Lift.Entry rule 44887 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-14,38,38⟩ 129 18 44887
    (Carrier.stop 130 schedule gridOrder377) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44887 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44887 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 72, 73, 78, 79, 81, 82, 85, 87, 89, 90, 95, 97, 99]

theorem transferred : RawEntry witness split 44887 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44887 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44887 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44887) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44887+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44887) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44887 frame ∧
      Highway (fun i => orbit v (44887+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order377
