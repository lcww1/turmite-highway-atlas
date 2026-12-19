import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder030 170 0xb00c00d00e00f01001101201301401500000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100200000000000000000000100000000000000100000100200000000100000000000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 5548
#last_grid gridOrder030 runOrder030

namespace Order030
def rule := Lift.literal 169 [10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 79, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 97, 99, 110, 122, 134, 146, 158]
def split : Second.Split 10 := ⟨0,2,8,7,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xb00c00d00e00f01001101201301401500000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100200000000000000000000100000000000000100000100200000000100000000000100200000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 79, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 97, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=169) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 79, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 97, 99, 110, 122, 134, 146, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 5548 (start 19) gridOrder030 := runOrder030

theorem grid : Lift.gate 170 21 19 frame split 42561
    (Carrier.stop 170 schedule gridOrder030) = true := by decide +kernel

theorem entered : Lift.Entry rule 42561 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-21,35,38⟩ 169 19 42561
    (Carrier.stop 170 schedule gridOrder030) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42561 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42561 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 99 [10, 22, 34, 46, 58, 69, 70, 71, 74, 75, 76, 78, 79, 82, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 97, 99]

theorem transferred : RawEntry witness split 42561 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42561 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42561 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42561) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42561+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=42561) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42561 frame ∧
      Highway (fun i => orbit v (42561+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order030
