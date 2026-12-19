import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder150 154 0xb00c00d00e00f01001100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000100200000100000100200300000100200300000100000000100200300400500000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 17 "" 16384 4765
#last_grid gridOrder150 runOrder150

namespace Order150
def rule := Lift.literal 153 [10, 22, 34, 46, 58, 72, 73, 79, 80, 82, 86, 90, 92, 95, 96, 97, 98, 99, 110, 122, 134, 146]
def split : Second.Split 10 := ⟨6,4,3,1,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(34,-6),.east⟩
def schedule := 0xb00c00d00e00f01001100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000000000000000100200000100000100200300000100200300000100000000100200300400500000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 154 schedule :=
  Lift.checked (k:=153) (rs:=[10, 22, 34, 46, 58, 72, 73, 79, 80, 82, 86, 90, 92, 95, 96, 97, 98, 99, 110, 122, 134, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=153) (rs:=[10, 22, 34, 46, 58, 72, 73, 79, 80, 82, 86, 90, 92, 95, 96, 97, 98, 99, 110, 122, 134, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 154 schedule 4765 (start 17) gridOrder150 := runOrder150

theorem grid : Lift.gate 154 19 17 frame split 52688
    (Carrier.stop 154 schedule gridOrder150) = true := by decide +kernel

theorem entered : Lift.Entry rule 52688 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-13,49,36⟩ 153 17 52688
    (Carrier.stop 154 schedule gridOrder150) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52688 ≤ 153 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52688 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 72, 73, 79, 80, 82, 86, 90, 92, 95, 96, 97, 98, 99]

theorem transferred : RawEntry witness split 52688 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52688 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52688 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=52688) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52688+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=52688) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 153 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52688 frame ∧
      Highway (fun i => orbit v (52688+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=153) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order150
