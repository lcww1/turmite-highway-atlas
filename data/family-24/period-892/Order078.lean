import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder078 152 0xb00000000100000100000000100000100200300400000000100200000000100000100000000100200000100200300000100200300400500600700800900000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 11 "" 16384 2055
#last_grid gridOrder078 runOrder078

namespace Order078
def rule := Lift.literal 151 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 120, 124, 127, 128, 130, 132, 133, 136, 137, 142, 144, 145, 147, 149, 150]
def split : Second.Split 10 := ⟨7,1,9,0,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xb00000000100000100000000100000100200300400000000100200000000100000100000000100200000100200300000100200300400500600700800900000100200300400500600700800900a00000000000000000100200300400000100200000000000000100200000000100200300400500000000000100000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 120, 124, 127, 128, 130, 132, 133, 136, 137, 142, 144, 145, 147, 149, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=151) (rs:=[10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 120, 124, 127, 128, 130, 132, 133, 136, 137, 142, 144, 145, 147, 149, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 2055 (start 11) gridOrder078 := runOrder078

theorem grid : Lift.gate 152 19 11 frame split 22572
    (Carrier.stop 152 schedule gridOrder078) = true := by decide +kernel

theorem entered : Lift.Entry rule 22572 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,29,30⟩ 151 11 22572
    (Carrier.stop 152 schedule gridOrder078) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22572 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22572 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [10, 22, 34, 46, 58, 69, 70, 72, 73, 74, 80, 81, 84, 85, 86, 87, 90, 95, 96, 97, 98, 99, 110, 120, 124, 127, 128, 130, 132, 133, 136, 137, 142, 144, 145, 147, 149, 150]

theorem transferred : RawEntry witness split 22572 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22572 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22572 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22572) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22572+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=22572) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22572 frame ∧
      Highway (fun i => orbit v (22572+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order078
